module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Geometry.Plane.Point.Vector.Matrix

-- Reduce the original inverse quotient and reuse its private axis and width readbacks.
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The actual inverse derivative of a regular graph strip -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero environment_one)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (transform transform_determinant transform_mul transform_identity)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original inverse always preserves the horizontal coordinate, even outside the strip. -/
public theorem inverse_eval_x (strip : GraphStrip) (physical : Point Rational) :
    (strip.inverse.eval physical).x = physical.x :=
  x_read physical

/-- Forward evaluation recovers a physical point from its original inverse coordinates.

The original two graph denominators and positive width are supplied by
horizontal membership. The position recovery also holds when the point's
ordinate lies outside the two graphs.
-/
public theorem forward_inverse_eval {strip : GraphStrip} (regular : strip.Regular)
    (physical : Point Rational) (inside : strip.horizontal.Contains physical.x) :
    strip.forward.eval (strip.inverse.eval physical) = physical := by
  have sourceInside : strip.horizontal.Contains (strip.inverse.eval physical).x :=
    (inverse_eval_x strip physical).symm ▸ inside
  have nonzero := (Arithmetic.sub_pos_direct (regular.ordered _ inside)).ne'
  rw [forward_eval regular _ sourceInside, inverse_eval regular physical inside]
  apply Point.ext
  · rfl
  · change strip.lowerAt physical.x + (physical.y - strip.lowerAt physical.x) /
      (strip.upperAt physical.x - strip.lowerAt physical.x) *
      (strip.upperAt physical.x - strip.lowerAt physical.x) = physical.y
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    ring1

/-- The horizontal derivative of the restricted ordinate reads the original partial on the axis. -/
private theorem onAxis_along (ordinate : RationalFunction 2) (point : Point Rational)
    (defined : ordinate.Defined (environment ⟨point.x, 0⟩)) :
    ((onAxis ordinate).derivative 0).eval (environment point) =
      (ordinate.derivative 0).eval (environment ⟨point.x, 0⟩) := by
  let coordinates := environment axis
  let source := environment point
  let image := fun index => (coordinates index).eval source
  have actual (index : Fin 2) : environment (⟨point.x, 0⟩ : Point Rational) index = image index := by
    have read := axis.coordinate_eval point index
    rw [axis_read] at read
    exact read
  have coordinateDefined := axis.coordinate_defined point (axis_defined point)
  have outer := ordinate.defined_congr _ _ actual defined
  have chain := ordinate.derivative_eval_compose coordinates source coordinateDefined outer 0
  change ((onAxis ordinate).derivative 0).eval source =
    (ordinate.derivative 0).eval image * _ + (ordinate.derivative 1).eval image * _ at chain
  have first : ((coordinates 0).derivative 0).eval source = 1 := x_derivative point 0
  have last : ((coordinates 1).derivative 0).eval source = 0 :=
    RationalFunction.derivative_eval_constant 0 source 0
  rw [first, last, mul_one, mul_zero, add_zero] at chain
  exact chain.trans ((ordinate.derivative 0).eval_congr _ _ (fun index => (actual index).symm))

/-- Values of either horizontal ordinate derivative are unchanged at the corresponding physical point. -/
private theorem onAxis_along_image {strip : GraphStrip} (regular : strip.Regular)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x)
    (ordinate : RationalFunction 2) (defined : ordinate.Defined (environment ⟨point.x, 0⟩)) :
    ((onAxis ordinate).derivative 0).eval (environment (strip.forward.eval point)) =
      ((onAxis ordinate).derivative 0).eval (environment point) := by
  have actual := congrArg (fun value : Point Rational => value.x) (forward_eval regular point inside)
  have same : (strip.forward.eval point).x = point.x := actual
  have imageDefined : ordinate.Defined (environment ⟨(strip.forward.eval point).x, 0⟩) := by
    rw [same]
    exact defined
  rw [onAxis_along _ _ imageDefined, same, onAxis_along _ _ defined]

/-- The first-coordinate derivative of the interpolated ordinate retains its two original graph slopes. -/
private theorem forward_along {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    (strip.forward.y.derivative 0).eval (environment point) =
      ((onAxis strip.lower).derivative 0).eval (environment point) +
        point.y * ((strip.width).derivative 0).eval (environment point) := by
  let source := environment point
  let lower := onAxis strip.lower
  have lowerDefined : lower.Defined source := onAxis_defined strip.lower point (regular.lowerDefined _ inside)
  have yDefined : yCoordinate.Defined source := coordinate_defined 1 point
  have widthDefined : strip.width.Defined source := width_defined regular point inside
  have vertical : (yCoordinate.derivative 0).eval source = 0 :=
    (RationalFunction.derivative_eval_coordinate source 1 0).trans (by decide +kernel)
  change ((lower.add (yCoordinate.mul strip.width)).derivative 0).eval source = _
  have ordinate : yCoordinate.eval source = point.y := y_read point
  rw [RationalFunction.derivative_eval_add 0 source lower (yCoordinate.mul strip.width) lowerDefined
      (RationalFunction.defined_mul _ _ _ yDefined widthDefined),
    RationalFunction.derivative_eval_mul 0 source yCoordinate strip.width yDefined widthDefined,
    vertical, zero_mul, zero_add, ordinate]

/-- At the corresponding physical point the inverse ordinate has the reciprocal width and inverse shear. -/
private theorem inverse_y_entries {strip : GraphStrip} (regular : strip.Regular)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x) :
    let image := strip.forward.eval point
    let width := strip.upperAt point.x - strip.lowerAt point.x
    (strip.inverse.y.derivative 0).eval (environment image) =
      -(strip.forward.y.derivative 0).eval (environment point) / width ∧
    (strip.inverse.y.derivative 1).eval (environment image) = 1 / width := by
  let image := strip.forward.eval point
  let source := environment point
  let target := environment image
  let lower := onAxis strip.lower
  let width := strip.upperAt point.x - strip.lowerAt point.x
  have forward := forward_eval regular point inside
  have actual := congrArg (fun value : Point Rational => value.x) forward
  have same : image.x = point.x := actual
  have targetInside : strip.horizontal.Contains image.x := same.symm ▸ inside
  have lowerDefined : lower.Defined target := onAxis_defined strip.lower image (regular.lowerDefined _ targetInside)
  have upperDefined : (onAxis strip.upper).Defined target :=
    onAxis_defined strip.upper image (regular.upperDefined _ targetInside)
  have yDefined : yCoordinate.Defined target := coordinate_defined 1 image
  have widthDefined : strip.width.Defined target := width_defined regular image targetInside
  have widthRead : strip.width.eval target = width :=
    (width_read regular image targetInside).trans (congrArg
      (fun abscissa => strip.upperAt abscissa - strip.lowerAt abscissa) same)
  have positive : 0 < width := Arithmetic.sub_pos_direct (regular.ordered _ inside)
  have widthNonzero : strip.width.eval target ≠ 0 := fun zero => positive.ne' (widthRead.symm.trans zero)
  have differenceDefined : (yCoordinate.sub lower).Defined target :=
    RationalFunction.defined_sub _ _ _ yDefined lowerDefined
  have offset : (yCoordinate.sub lower).eval target = point.y * width := by
    have ordinate : yCoordinate.eval target = image.y := y_read image
    have lowerRead : lower.eval target = strip.lowerAt image.x :=
      onAxis_read strip.lower image (regular.lowerDefined _ targetInside)
    rw [RationalFunction.eval_sub target yCoordinate lower yDefined lowerDefined, ordinate, lowerRead, same]
    change image.y - strip.lowerAt point.x = _
    have actual := congrArg (fun value : Point Rational => value.y) forward
    have value : image.y = strip.lowerAt point.x + point.y * width := actual
    rw [value]
    change strip.lowerAt point.x + point.y * width - strip.lowerAt point.x = _
    ring1
  have originalLower : (lower.derivative 0).eval target = (lower.derivative 0).eval source :=
    onAxis_along_image regular point inside strip.lower (regular.lowerDefined _ inside)
  have originalUpper : ((onAxis strip.upper).derivative 0).eval target =
      ((onAxis strip.upper).derivative 0).eval source :=
    onAxis_along_image regular point inside strip.upper (regular.upperDefined _ inside)
  have widthAlong : (strip.width.derivative 0).eval target = (strip.width.derivative 0).eval source := by
    change (((onAxis strip.upper).sub lower).derivative 0).eval target =
      (((onAxis strip.upper).sub lower).derivative 0).eval source
    rw [RationalFunction.derivative_eval_sub 0 target (onAxis strip.upper) lower upperDefined lowerDefined,
      RationalFunction.derivative_eval_sub 0 source (onAxis strip.upper) lower
        (onAxis_defined _ _ (regular.upperDefined _ inside)) (onAxis_defined _ _ (regular.lowerDefined _ inside)),
      originalUpper, originalLower]
  have widthAcross : (strip.width.derivative 1).eval target = 0 := by
    change (((onAxis strip.upper).sub lower).derivative 1).eval target = 0
    rw [RationalFunction.derivative_eval_sub 1 target (onAxis strip.upper) lower upperDefined lowerDefined,
      onAxis_vertical _ _ (regular.upperDefined _ targetInside),
      onAxis_vertical _ _ (regular.lowerDefined _ targetInside)]
    decide +kernel
  have yAlong : (yCoordinate.derivative 0).eval target = 0 :=
    (RationalFunction.derivative_eval_coordinate target 1 0).trans (by decide +kernel)
  have squareNonzero := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have divideSquare (numerator : Rational) :
      (numerator * width) / (width * width) = numerator / width := by
    apply Fraction.Field.mul_right_cancel_of_ne squareNonzero
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero]
    calc
      numerator * width = ((numerator / width) * width) * width := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
      _ = (numerator / width) * (width * width) := by ring1
  change ((yCoordinate.sub lower).div strip.width |>.derivative 0).eval target = _ ∧
    ((yCoordinate.sub lower).div strip.width |>.derivative 1).eval target = _
  constructor
  · rw [RationalFunction.derivative_eval_div 0 target (yCoordinate.sub lower) strip.width
        differenceDefined widthDefined widthNonzero,
      RationalFunction.derivative_eval_sub 0 target yCoordinate lower yDefined lowerDefined, yAlong, originalLower,
      widthAlong, widthRead, offset, forward_along regular point inside]
    let L := (lower.derivative 0).eval source
    let H := (strip.width.derivative 0).eval source
    have factored : (0 - L) * width - (point.y * width) * H = -(L + point.y * H) * width := by ring1
    rw [factored, divideSquare]
  · rw [RationalFunction.derivative_eval_div 1 target (yCoordinate.sub lower) strip.width
        differenceDefined widthDefined widthNonzero,
      RationalFunction.derivative_eval_sub 1 target yCoordinate lower yDefined lowerDefined, y_vertical,
      onAxis_vertical _ _ (regular.lowerDefined _ targetInside), widthRead, widthAcross]
    have factored : (1 - 0) * width - (yCoordinate.sub lower).eval target * 0 = 1 * width := by ring1
    rw [factored, divideSquare]

/-- The original inverse Jacobian is the triangular inverse of the original forward Jacobian.

Both sides are evaluated using supplied expression banks and the exact
physical image of the source point. Positive strip height makes each
displayed quotient defined, including at an endpoint of the strip.
-/
public theorem inverse_jacobian {strip : GraphStrip} (regular : strip.Regular)
    (forward : RationalMap.Expressions strip.forward) (inverse : RationalMap.Expressions strip.inverse)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x) :
    let J := Matrix.RationalFunctions.eval (environment point) forward.jacobian
    let width := strip.upperAt point.x - strip.lowerAt point.x
    Matrix.RationalFunctions.eval (environment (strip.forward.eval point)) inverse.jacobian =
      ⟨1, 0, -J.c / width, 1 / width⟩ := by
  have lower := inverse_y_entries regular point inside
  dsimp only at lower ⊢
  rw [inverse.jacobian_eq, forward.jacobian_eq, inverse.first_eq 0 0, inverse.first_eq 1 0,
    inverse.first_eq 0 1, inverse.first_eq 1 1, forward.first_eq 0 1]
  exact Matrix.ext (x_derivative _ 0) (x_derivative _ 1) lower.1 lower.2

/-- The original inverse and forward Jacobians compose to the identity at their corresponding points. -/
public theorem inverse_jacobian_mul {strip : GraphStrip} (regular : strip.Regular)
    (forward : RationalMap.Expressions strip.forward) (inverse : RationalMap.Expressions strip.inverse)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x) :
    Matrix.mul (Matrix.RationalFunctions.eval (environment (strip.forward.eval point)) inverse.jacobian)
      (Matrix.RationalFunctions.eval (environment point) forward.jacobian) = Matrix.identity := by
  let J := Matrix.RationalFunctions.eval (environment point) forward.jacobian
  let width := strip.upperAt point.x - strip.lowerAt point.x
  have nonzero : width ≠ 0 := (Arithmetic.sub_pos_direct (regular.ordered _ inside)).ne'
  have ⟨along, across, height⟩ := jacobian_entries regular forward point inside
  rw [inverse_jacobian regular forward inverse point inside]
  apply Matrix.ext
  · change 1 * J.a + 0 * J.c = 1
    rw [along, zero_mul, add_zero, mul_one]
  · change 1 * J.b + 0 * J.d = 0
    rw [across, mul_zero, zero_mul, zero_add]
  · change -J.c / width * J.a + 1 / width * J.c = 0
    rw [along]
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = (-J.c / width * width) * 1 + (1 / width * width) * J.c := by ring1
      _ = _ := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
        ring1
  · change -J.c / width * J.b + 1 / width * J.d = 1
    rw [across, height, mul_zero, zero_add]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ nonzero

/-- The original inverse Jacobian pulls an actual chart-image tangent back to its own source vector. -/
public theorem inverse_jacobian_transform {strip : GraphStrip} (regular : strip.Regular)
    (forward : RationalMap.Expressions strip.forward) (inverse : RationalMap.Expressions strip.inverse)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x) (vector : Point Rational) :
    let J := Matrix.RationalFunctions.eval (environment point) forward.jacobian
    let K := Matrix.RationalFunctions.eval (environment (strip.forward.eval point)) inverse.jacobian
    transform K (transform J vector) = vector := by
  dsimp only
  rw [← transform_mul, inverse_jacobian_mul regular forward inverse point inside, transform_identity]

/-- A physical ray pulled back by the original inverse Jacobian preserves determinant signs.

The signed determinant of the two pulled-back vectors is their original
physical determinant divided by the positive strip height.
-/
public theorem inverse_jacobian_determinant {strip : GraphStrip} (regular : strip.Regular)
    (forward : RationalMap.Expressions strip.forward) (inverse : RationalMap.Expressions strip.inverse)
    (point : Point Rational) (inside : strip.horizontal.Contains point.x) (first last : Point Rational) :
    let K := Matrix.RationalFunctions.eval (environment (strip.forward.eval point)) inverse.jacobian
    positionDeterminant (transform K first) (transform K last) =
      positionDeterminant first last / (strip.upperAt point.x - strip.lowerAt point.x) := by
  dsimp only
  rw [transform_determinant, inverse_jacobian regular forward inverse point inside]
  let width := strip.upperAt point.x - strip.lowerAt point.x
  let J := Matrix.RationalFunctions.eval (environment point) forward.jacobian
  have determinant : (⟨1, 0, -J.c / width, 1 / width⟩ : Matrix Rational).determinant = 1 / width := by
    change 1 * (1 / width) - 0 * (-J.c / width) = 1 / width
    ring1
  rw [determinant]
  have nonzero : width ≠ 0 := (Arithmetic.sub_pos_direct (regular.ordered _ inside)).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    (1 / width) * positionDeterminant first last * width =
        ((1 / width) * width) * positionDeterminant first last := by ring1
    _ = positionDeterminant first last := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, one_mul]
    _ = (positionDeterminant first last / width) * width :=
      (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
