module

public import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Fraction.Compatibility

/-!
# Rational frames at original metric rays

The actual ray supplies pairing and signed determinant coordinates. A retained
positive square-factor map scales the latter into the original common
parameter. The stored quadrance controls this rational frame's pullback;
matching quadrances construct an oriented isometry between the original rays.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Point.Vector (transform)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- The two actual metric-turn readings have the original bilinear quadrance scale.

Pairing and oriented area are coordinates at the same original base vector.
Their determinant-weighted pairing equals that base quadrance times the
original metric pairing; no normalized vector or root is introduced. -/
theorem turn_pairing {K : Type*} [ExplicitField K] (form : Gram K) (base left right : Point K) :
    form.pairing base left * form.pairing base right +
      form.determinant * positionDeterminant base left * positionDeterminant base right =
        form.quadrance base * form.pairing left right := by
  unfold quadrance pairing positionDeterminant
  rewrite [form.determinant_coordinate, form.symmetric]
  ring1

namespace Frame

/-- The original ray's rational pairing and common-parameter area coordinates as a matrix. -/
@[expose] def coordinateMatrix {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis : Point Rational) : Matrix2 Rational :=
  ⟨form.matrix.a * axis.x + form.matrix.c * axis.y, form.matrix.b * axis.x + form.matrix.d * axis.y,
    -change.factor * axis.y, change.factor * axis.x⟩

/-- Scaling the original axis scales every entry of its actual rational coordinate frame by that same factor. -/
theorem coordinateMatrix_scale {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis : Point Rational) (factor : Rational) :
    coordinateMatrix form change ⟨factor * axis.x, factor * axis.y⟩ =
      Matrix2.scalarScale factor (coordinateMatrix form change axis) := by
  apply Matrix2.ext <;> unfold coordinateMatrix Matrix2.scalarScale <;> ring1

/-- The actual coordinate matrix reads the original pairing and the same retained factor times oriented area. -/
theorem coordinateMatrix_apply {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis vector : Point Rational) :
    transform (coordinateMatrix form change axis) vector =
      ⟨form.pairing axis vector, change.factor * positionDeterminant axis vector⟩ := by
  apply Point.ext <;> unfold coordinateMatrix transform pairing positionDeterminant <;> ring1

/-- The original coordinate matrix determinant is the retained factor times the actual axis quadrance. -/
theorem coordinateMatrix_determinant {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis : Point Rational) :
    (coordinateMatrix form change axis).determinant = change.factor * form.quadrance axis := by
  unfold coordinateMatrix Matrix2.determinant quadrance pairing
  ring1

/-- The displayed common-coordinate pairing has exactly the original axis quadrance scale. -/
theorem coordinateMatrix_pairing {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis left right : Point Rational) :
    (transform (coordinateMatrix form change axis) left).x *
        (transform (coordinateMatrix form change axis) right).x +
      parameter * (transform (coordinateMatrix form change axis) left).y *
        (transform (coordinateMatrix form change axis) right).y =
          form.quadrance axis * form.pairing left right := by
  rewrite [coordinateMatrix_apply, coordinateMatrix_apply]
  change form.pairing axis left * form.pairing axis right +
    parameter * (change.factor * positionDeterminant axis left) *
      (change.factor * positionDeterminant axis right) = _
  calc
    _ = form.pairing axis left * form.pairing axis right +
        (change.factor * change.factor * parameter) * positionDeterminant axis left *
          positionDeterminant axis right := by ring1
    _ = form.pairing axis left * form.pairing axis right +
        form.determinant * positionDeterminant axis left * positionDeterminant axis right :=
      congrArg (fun scalar : Rational => form.pairing axis left * form.pairing axis right +
        scalar * positionDeterminant axis left * positionDeterminant axis right) change.parameter_eq.symm
    _ = _ := form.turn_pairing axis left right

end Frame

set_option genInjectivity false in
/-- A retained rational frame at an original metric ray in the supplied original common parameter.

The original form, parameter map and axis remain indices. The positive cached
quadrance and actual invertible coordinate matrix are retained once. -/
structure Frame {parameter : Rational} (form : Gram Rational)
    (change : Pair.ParameterMap Rational form.determinant parameter) (axis : Point Rational) where
  /-- The retained actual original axis quadrance. -/
  quadrance : Rational
  /-- The cache is the original form's quadrance of that same axis. -/
  quadrance_eq : quadrance = form.quadrance axis
  /-- The original retained quadrance is strictly positive. -/
  positive : 0 < quadrance
  /-- The actual original ray coordinate map, with its invertibility evidence. -/
  map : Matrix2.Invertible Rational
  /-- The retained matrix uses those same original pairing and area coordinates. -/
  map_eq : map.matrix = Frame.coordinateMatrix form change axis
  /-- The original retained coordinate map preserves orientation. -/
  oriented : 0 < map.matrix.determinant

constructive_injectivity Frame

namespace Frame

variable {parameter : Rational} {form : Gram Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}

/-- A retained frame at the first coordinate axis reads its original metric row and parameter-map factor. -/
theorem first_axis_matrix (frame : Frame form change (⟨1, 0⟩ : Point Rational)) :
    frame.map.matrix = ⟨form.matrix.a, form.matrix.b, 0, change.factor⟩ := by
  rewrite [frame.map_eq]
  apply Matrix2.ext <;> dsimp only [coordinateMatrix] <;> ring1

/-- Adopt an already retained positive original quadrance and compute its rational coordinate matrix once. -/
@[expose] def ofQuadrance (change : Pair.ParameterMap Rational form.determinant parameter)
    (factorPositive : 0 < change.factor) (axis : Point Rational) (quadrance : Rational)
    (quadrance_eq : quadrance = form.quadrance axis) (positive : 0 < quadrance) : Frame form change axis :=
  let matrix := coordinateMatrix form change axis
  let oriented : 0 < matrix.determinant := by
    rewrite [coordinateMatrix_determinant, ← quadrance_eq]
    exact Arithmetic.mul_pos_direct factorPositive positive
  ⟨quadrance, quadrance_eq, positive, ⟨matrix, oriented.ne'⟩, rfl, oriented⟩

/-- Compute one original positive-metric ray quadrance and retain its actual rational frame. -/
@[expose] def ofAxis (positive : form.Positive) (change : Pair.ParameterMap Rational form.determinant parameter)
    (factorPositive : 0 < change.factor) (axis : Point Rational) (nonzero : axis ≠ ⟨0, 0⟩) : Frame form change axis :=
  let quadrance := form.quadrance axis
  ofQuadrance change factorPositive axis quadrance rfl (form.quadrance_pos positive axis nonzero)

/-- Frames with equal original metrics, parameter factors and axes retain the same invertible coordinate map. -/
theorem map_congr {otherForm : Gram Rational}
    {otherChange : Pair.ParameterMap Rational otherForm.determinant parameter} {otherAxis : Point Rational}
    (original : Frame form change axis) (refined : Frame otherForm otherChange otherAxis)
    (form_eq : otherForm = form) (change_eq : otherChange.factor = change.factor) (axis_eq : otherAxis = axis) :
    refined.map = original.map := by
  have coordinate_eq : coordinateMatrix otherForm otherChange otherAxis = coordinateMatrix form change axis := by
    rewrite [axis_eq]
    have matrix_eq : otherForm.matrix = form.matrix := congrArg Gram.matrix form_eq
    apply Matrix2.ext <;> unfold coordinateMatrix <;> rewrite [matrix_eq, change_eq] <;> rfl
  exact Matrix2.Invertible.eq_of_matrix_eq
    (refined.map_eq.trans (coordinate_eq.trans original.map_eq.symm))

/-- Frames with the same metric and parameter factor scale their cached matrices with their supplied axis scale.

The two frames retain their own form, parameter-map and axis indices. Equality
of the metric and factor transports only coordinate readbacks; neither frame
nor its retained quadrance is reconstructed.
-/
theorem map_eq_of_axis_scale {otherForm : Gram Rational}
    {otherChange : Pair.ParameterMap Rational otherForm.determinant parameter} {otherAxis : Point Rational}
    (original : Frame form change axis) (refined : Frame otherForm otherChange otherAxis) (factor : Rational)
    (form_eq : otherForm = form) (change_eq : otherChange.factor = change.factor)
    (axis_eq : otherAxis = ⟨factor * axis.x, factor * axis.y⟩) :
    refined.map.matrix = Matrix2.scalarScale factor original.map.matrix := by
  rewrite [refined.map_eq, original.map_eq, axis_eq]
  have matrix_eq : otherForm.matrix = form.matrix := congrArg Gram.matrix form_eq
  calc
    coordinateMatrix otherForm otherChange ⟨factor * axis.x, factor * axis.y⟩ =
        coordinateMatrix form change ⟨factor * axis.x, factor * axis.y⟩ := by
      apply Matrix2.ext <;> unfold coordinateMatrix <;> rewrite [matrix_eq, change_eq] <;> rfl
    _ = _ := coordinateMatrix_scale form change axis factor

/-- Transporting the original metric, axis and parameter factor identifies the same actual coordinate-frame maps.

Both frames retain their original forms, axes and cached invertible matrices.
The original oriented isometry transports the axis and the common-parameter
factor; the resulting equality concerns these same retained maps.
-/
theorem map_isometry {sourceForm targetForm : Gram Rational}
    {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    {sourceAxis targetAxis : Point Rational} {map : Matrix2.Invertible Rational}
    (source : Frame sourceForm sourceChange sourceAxis) (target : Frame targetForm targetChange targetAxis)
    (isometry : Isometry sourceForm targetForm map)
    (axis_eq : targetAxis = transform map.matrix sourceAxis)
    (factor_eq : sourceChange.factor = targetChange.factor * isometry.factor) :
    source.map = Matrix2.Invertible.mul target.map map := by
  apply Matrix2.Invertible.eq_of_matrix_eq
  change source.map.matrix = Matrix2.mul target.map.matrix map.matrix
  rewrite [source.map_eq, target.map_eq]
  have metric : sourceForm.matrix = (targetForm.pullback map.matrix).matrix :=
    isometry.matrix_eq.trans (congrArg Gram.matrix isometry.pullback_eq)
  change (⟨sourceForm.matrix.a * sourceAxis.x + sourceForm.matrix.c * sourceAxis.y,
    sourceForm.matrix.b * sourceAxis.x + sourceForm.matrix.d * sourceAxis.y,
    -sourceChange.factor * sourceAxis.y, sourceChange.factor * sourceAxis.x⟩ : Matrix2 Rational) = _
  rewrite [metric, axis_eq, factor_eq, isometry.factor_eq]
  apply Matrix2.ext <;>
    dsimp only [coordinateMatrix, pullback, ofMatrix, Matrix2.mul, Matrix2.transpose,
      Matrix2.determinant, transform] <;>
    try rewrite [targetForm.symmetric]
  all_goals ring1

/-- The same retained frame pairs common coordinates with its original cached quadrance scale. -/
theorem pairing (frame : Frame form change axis) (left right : Point Rational) :
    (transform frame.map.matrix left).x * (transform frame.map.matrix right).x +
      parameter * (transform frame.map.matrix left).y * (transform frame.map.matrix right).y =
        frame.quadrance * form.pairing left right := by
  rewrite [frame.map_eq]
  exact (coordinateMatrix_pairing form change axis left right).trans
    (congrArg (fun value : Rational => value * form.pairing left right) frame.quadrance_eq.symm)

/-- The actual retained frame coordinates read the original metric turn through its same parameter map.

Both the original frame matrix and the metric/axis/parameter indices remain
unchanged. The equality uses only their retained matrix readback; no frame,
quadrance, inverse or normalized direction is reconstructed.
-/
theorem coordinates (frame : Frame form change axis) (vector : Point Rational) :
    (⟨(transform frame.map.matrix vector).x,
      (transform frame.map.matrix vector).y⟩ : Pair Rational parameter) =
      change.apply (form.turn axis vector) := by
  rewrite [frame.map_eq, coordinateMatrix_apply]
  rfl

/-- Two actual coordinate-frame readings compose to the original axis-frame reading with its first metric factor.

The same canonical-axis frame reads the actual axis and vector; conjugating
its axis reading and multiplying its vector reading gives the retained
arbitrary-axis frame's coordinates. The intrinsic metric-turn composition
and original parameter-map laws derive the coefficient; no direction,
scan, source or winding comparison is assumed.
-/
theorem conjugate_coordinates (coordinate : Frame form change (⟨1, 0⟩ : Point Rational))
    (frame : Frame form change axis) (vector : Point Rational) :
    (⟨(transform coordinate.map.matrix axis).x,
      (transform coordinate.map.matrix axis).y⟩ : Pair Rational parameter).conjugate *
      ⟨(transform coordinate.map.matrix vector).x, (transform coordinate.map.matrix vector).y⟩ =
      Pair.scale form.matrix.a
        ⟨(transform frame.map.matrix vector).x, (transform frame.map.matrix vector).y⟩ := by
  rewrite [coordinate.coordinates axis, coordinate.coordinates vector, frame.coordinates vector,
    ← change.apply_conjugate, ← change.apply_mul, ← form.turn_reverse,
    form.turn_compose, change.apply_scale]
  have first : form.quadrance (⟨1, 0⟩ : Point Rational) = form.matrix.a := by
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  exact congrArg (fun scalar => Pair.scale scalar (change.apply (form.turn axis vector))) first

/-- The original axis reads the same retained positive quadrance on the included common-coordinate ray. -/
theorem axis_readback (frame : Frame form change axis) :
    transform frame.map.matrix axis = ⟨frame.quadrance, 0⟩ := by
  rewrite [frame.map_eq, coordinateMatrix_apply]
  apply Point.ext
  · exact frame.quadrance_eq.symm
  · change change.factor * (axis.x * axis.y - axis.x * axis.y) = 0
    ring1

/-- The retained frame determinant is its original parameter factor times the same cached axis quadrance. -/
theorem determinant_readback (frame : Frame form change axis) :
    frame.map.matrix.determinant = change.factor * frame.quadrance := by
  rewrite [frame.map_eq, coordinateMatrix_determinant, ← frame.quadrance_eq]
  rfl

/-- Two actual frame readings recover the same intrinsic turn with the retained positive quadrance scale.

The original matrix, parameter map, vectors and quadrance remain unchanged.
Conjugate multiplication uses their actual coordinate readings; the metric
turn composition supplies the scalar without a direction or winding premise.
-/
theorem turn_coordinates (frame : Frame form change axis) (left right : Point Rational) :
    (⟨(transform frame.map.matrix left).x,
      (transform frame.map.matrix left).y⟩ : Pair Rational parameter).conjugate *
      ⟨(transform frame.map.matrix right).x, (transform frame.map.matrix right).y⟩ =
      Pair.scale frame.quadrance (change.apply (form.turn left right)) := by
  rewrite [frame.coordinates left, frame.coordinates right, ← change.apply_conjugate,
    ← change.apply_mul, ← form.turn_reverse, form.turn_compose, change.apply_scale, ← frame.quadrance_eq]
  rfl

/-- The actual relative frame-coordinate pair of two nonzero original rays is nonzero.

The source metric is genuinely positive. Its actual turn is nonzero, and
the same retained parameter map and positive frame quadrance preserve it.
-/
theorem turn_coordinates_nonzero (frame : Frame form change axis) (positive : form.Positive)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    (⟨(transform frame.map.matrix left).x,
      (transform frame.map.matrix left).y⟩ : Pair Rational parameter).conjugate *
      ⟨(transform frame.map.matrix right).x, (transform frame.map.matrix right).y⟩ ≠ 0 := by
  rewrite [frame.turn_coordinates]
  exact Direction.scale_nonzero frame.quadrance frame.positive _
    (change.apply_nonzero _ (form.turn_ne_zero positive left right leftNonzero rightNonzero))

/-- The actual normalized relative frame-coordinate reading is the transported original metric direction.

Only the retained positive quadrance is removed by normalization. This is a
pointwise direction identity; it assigns neither a signed lift nor a winding
to a path joining the original rays.
-/
theorem direction_coordinates (frame : Frame form change axis) (positive : form.Positive)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    Direction.transport change (form.direction positive left right leftNonzero rightNonzero) =
      Direction.ofPair
        ((⟨(transform frame.map.matrix left).x,
          (transform frame.map.matrix left).y⟩ : Pair Rational parameter).conjugate *
          ⟨(transform frame.map.matrix right).x, (transform frame.map.matrix right).y⟩)
        (frame.turn_coordinates_nonzero positive left right leftNonzero rightNonzero) := by
  change Direction.transport change (Direction.ofPair (form.turn left right) _) = _
  rewrite [Direction.transport_ofPair]
  apply (Direction.ofPair_eq_iff _ _ _ _).mpr
  exact ⟨frame.quadrance, frame.positive, frame.turn_coordinates left right⟩

variable {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {sourceAxis targetAxis : Point Rational}

/-- The supplied original inverse and retained product identify the actual two frame coordinate readings. -/
theorem transition_coordinates (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis)
    (inverseTarget : Matrix2.Invertible Rational) (inverse_eq : inverseTarget = target.map.inverse)
    (map : Matrix2.Invertible Rational) (map_eq : map = Matrix2.Invertible.mul inverseTarget source.map)
    (vector : Point Rational) :
    transform target.map.matrix (transform map.matrix vector) = transform source.map.matrix vector := by
  cases inverse_eq
  cases map_eq
  change transform target.map.matrix (transform (Matrix2.mul target.map.inverse.matrix source.map.matrix) vector) = _
  rewrite [Point.Vector.transform_mul, Point.Vector.transform_after_inverse]
  rfl

/-- Matching original quadrances make the retained frame product preserve the actual two original metrics. -/
theorem transition_pairing (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (quadrance_eq : source.quadrance = target.quadrance)
    (inverseTarget : Matrix2.Invertible Rational) (inverse_eq : inverseTarget = target.map.inverse)
    (map : Matrix2.Invertible Rational) (map_eq : map = Matrix2.Invertible.mul inverseTarget source.map)
    (left right : Point Rational) :
    targetForm.pairing (transform map.matrix left) (transform map.matrix right) = sourceForm.pairing left right := by
  have coordinatesLeft := transition_coordinates source target inverseTarget inverse_eq map map_eq left
  have coordinatesRight := transition_coordinates source target inverseTarget inverse_eq map map_eq right
  have transported := target.pairing (transform map.matrix left) (transform map.matrix right)
  rewrite [coordinatesLeft, coordinatesRight] at transported
  have scaled := transported.symm.trans (source.pairing left right)
  have same := congrArg (fun value : Rational => value * sourceForm.pairing left right) quadrance_eq
  exact Fraction.mul_left_cancel_of_nonzero target.positive.ne' (scaled.trans same)

/-- The retained original inverse and product preserve orientation between the actual two frames. -/
theorem transition_oriented (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis)
    (inverseTarget : Matrix2.Invertible Rational) (inverse_eq : inverseTarget = target.map.inverse)
    (map : Matrix2.Invertible Rational) (map_eq : map = Matrix2.Invertible.mul inverseTarget source.map) :
    0 < map.matrix.determinant := by
  cases inverse_eq
  cases map_eq
  change 0 < (Matrix2.mul target.map.inverse.matrix source.map.matrix).determinant
  rewrite [Matrix2.determinant_mul]
  have reciprocal : target.map.inverse.matrix.determinant = target.map.matrix.determinant⁻¹ :=
    Matrix2.determinant_normalized_adjugate target.map.matrix target.map.determinantNonzero
  rewrite [reciprocal]
  exact Arithmetic.mul_pos_direct (Field.inv_pos_direct target.oriented) source.oriented

set_option genInjectivity false in
/-- An actual original frame transition retaining its inverse, product, quadrance match and metric certificate. -/
structure Transition (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) where
  /-- The original cached axis quadrances agree. -/
  quadrance_eq : source.quadrance = target.quadrance
  /-- The original target frame's computed inverse is retained. -/
  inverseTarget : Matrix2.Invertible Rational
  /-- This is the actual inverse of that same target frame. -/
  inverse_eq : inverseTarget = target.map.inverse
  /-- The actual coordinate product from the original source into the original target. -/
  map : Matrix2.Invertible Rational
  /-- The product uses that same retained inverse and source matrix. -/
  map_eq : map = Matrix2.Invertible.mul inverseTarget source.map
  /-- The actual product is an oriented isometry of the original two Gram forms. -/
  isometry : Isometry sourceForm targetForm map
  /-- The original source axis maps to the original target axis. -/
  axis_eq : transform map.matrix sourceAxis = targetAxis

constructive_injectivity Transition

namespace Transition

variable {source : Frame sourceForm sourceChange sourceAxis} {target : Frame targetForm targetChange targetAxis}

/-- The actual retained transition matrix is the product of the same target-frame inverse and source frame. -/
theorem matrix_readback (transition : Transition source target) :
    transition.map.matrix = Matrix2.mul target.map.inverse.matrix source.map.matrix := by
  rewrite [transition.map_eq, transition.inverse_eq]
  rfl

/-- Equal retained source and target frame maps give equal actual transitions on their original frame owners. -/
theorem map_eq_of_frames {otherSourceForm otherTargetForm : Gram Rational}
    {otherSourceChange : Pair.ParameterMap Rational otherSourceForm.determinant parameter}
    {otherTargetChange : Pair.ParameterMap Rational otherTargetForm.determinant parameter}
    {otherSourceAxis otherTargetAxis : Point Rational}
    {otherSource : Frame otherSourceForm otherSourceChange otherSourceAxis}
    {otherTarget : Frame otherTargetForm otherTargetChange otherTargetAxis}
    (original : Transition source target) (refined : Transition otherSource otherTarget)
    (source_eq : otherSource.map = source.map) (target_eq : otherTarget.map = target.map) :
    refined.map = original.map := by
  apply Matrix2.Invertible.eq_of_matrix_eq
  rewrite [refined.matrix_readback, original.matrix_readback, source_eq, target_eq]
  rfl

/-- Matching original coordinate-frame maps give the identity as the actual retained transition. -/
theorem map_eq_identity (transition : Transition source target) (same : source.map = target.map) :
    transition.map = Matrix2.Invertible.identity (by decide) := by
  apply Matrix2.Invertible.eq_of_matrix_eq
  exact transition.matrix_readback.trans
    ((congrArg (Matrix2.mul target.map.inverse.matrix) (congrArg Matrix2.Invertible.matrix same)).trans
      (Matrix2.Invertible.inverse_mul_matrix target.map))

/-- A common nonzero scale on both original frame matrices preserves their actual retained transition.

Both transitions and all four frames remain inputs with their original forms,
parameter maps and axes. The equalities concern their actual cached matrices;
the reciprocal target scale cancels the source scale in the retained product.
-/
theorem map_eq_of_scaled_frames {otherSourceForm otherTargetForm : Gram Rational}
    {otherSourceChange : Pair.ParameterMap Rational otherSourceForm.determinant parameter}
    {otherTargetChange : Pair.ParameterMap Rational otherTargetForm.determinant parameter}
    {otherSourceAxis otherTargetAxis : Point Rational}
    {otherSource : Frame otherSourceForm otherSourceChange otherSourceAxis}
    {otherTarget : Frame otherTargetForm otherTargetChange otherTargetAxis}
    (original : Transition source target) (refined : Transition otherSource otherTarget)
    (factor : Rational) (nonzero : factor ≠ 0)
    (source_eq : otherSource.map.matrix = Matrix2.scalarScale factor source.map.matrix)
    (target_eq : otherTarget.map.matrix = Matrix2.scalarScale factor target.map.matrix) :
    refined.map = original.map := by
  apply Matrix2.Invertible.eq_of_matrix_eq
  have inverse_eq := Matrix2.Invertible.inverse_matrix_eq_of_scalarScale factor nonzero target_eq
  rewrite [refined.matrix_readback, original.matrix_readback, inverse_eq, source_eq,
    Matrix2.mul_scalarScale_both]
  have reciprocal : factor⁻¹ * factor = 1 := Fraction.Field.inv_mul_cancel factor nonzero
  rewrite [reciprocal, Matrix2.scalarScale_one]
  rfl

/-- The actual retained transition determinant transports the two original frame determinants. -/
theorem determinant_product (transition : Transition source target) :
    transition.map.matrix.determinant * target.map.matrix.determinant = source.map.matrix.determinant := by
  have inverse_eq := transition.inverse_eq
  have map_eq := transition.map_eq
  rewrite [map_eq, inverse_eq]
  change (Matrix2.mul target.map.inverse.matrix source.map.matrix).determinant *
    target.map.matrix.determinant = source.map.matrix.determinant
  have reciprocal : target.map.inverse.matrix.determinant = target.map.matrix.determinant⁻¹ :=
    Matrix2.determinant_normalized_adjugate target.map.matrix target.map.determinantNonzero
  rewrite [Matrix2.determinant_mul, reciprocal]
  calc
    _ = (target.map.matrix.determinant⁻¹ * target.map.matrix.determinant) *
        source.map.matrix.determinant := by ring1
    _ = _ := by
      rewrite [Fraction.Field.inv_mul_cancel _ target.map.determinantNonzero]
      exact Fraction.one_mul _

/-- The actual isometry factor agrees with the two original common-parameter factors after quadrance cancellation. -/
theorem factor_agreement (transition : Transition source target) :
    targetChange.factor * transition.isometry.factor = sourceChange.factor := by
  have determinants := transition.determinant_product
  rewrite [source.determinant_readback, target.determinant_readback, transition.quadrance_eq] at determinants
  have scaled : target.quadrance * (targetChange.factor * transition.map.matrix.determinant) =
      target.quadrance * sourceChange.factor := by
    calc
      _ = transition.map.matrix.determinant * (targetChange.factor * target.quadrance) := by ring1
      _ = sourceChange.factor * target.quadrance := determinants
      _ = _ := by ring1
  rewrite [transition.isometry.factor_eq]
  exact Fraction.mul_left_cancel_of_nonzero target.positive.ne' scaled

/-- The retained isometry factor is the exact original source factor times the target factor's reciprocal. -/
theorem factor_readback (transition : Transition source target) :
    transition.isometry.factor = sourceChange.factor * targetChange.factor⁻¹ := by
  calc
    _ = (targetChange.factor * transition.isometry.factor) * targetChange.factor⁻¹ := by
      have cancellation := Fraction.Field.mul_inv_cancel targetChange.factor targetChange.nonzero
      calc
        _ = transition.isometry.factor * 1 := (Fraction.Field.mul_one_direct _).symm
        _ = transition.isometry.factor * (targetChange.factor * targetChange.factor⁻¹) :=
          congrArg (fun value : Rational => transition.isometry.factor * value) cancellation.symm
        _ = _ := by ring1
    _ = _ := congrArg (fun value : Rational => value * targetChange.factor⁻¹) transition.factor_agreement

/-- Build the actual oriented metric transition from two original frames with matching retained axis quadrances. -/
@[expose] def ofFrames (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (quadrance_eq : source.quadrance = target.quadrance) :
    Transition source target :=
  let inverseTarget := target.map.inverse
  let map := Matrix2.Invertible.mul inverseTarget source.map
  let isometry : Isometry sourceForm targetForm map := Isometry.ofMatrix
    (transition_oriented source target inverseTarget rfl map rfl)
    (Gram.matrix_eq_of_pairing sourceForm (targetForm.pullback map.matrix) (fun left right =>
      (transition_pairing source target quadrance_eq inverseTarget rfl map rfl left right).symm.trans
        (targetForm.pullback_pairing map.matrix left right).symm))
  ⟨quadrance_eq, inverseTarget, rfl, map, rfl, isometry, by
    have same := transition_coordinates source target inverseTarget rfl map rfl sourceAxis
    rewrite [source.axis_readback, quadrance_eq, ← target.axis_readback] at same
    have recovered := congrArg (transform target.map.inverse.matrix) same
    rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at recovered
    exact recovered⟩

end Transition

end Frame

end Purelib.Geometry.Plane.Metric.Gram

namespace Purelib.Geometry.Plane.Metric.Gram.Frame.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Exact changes of two retained coordinate maps conjugate their actual relative matrix product. -/
private theorem relative_product (source target refinedSource refinedTarget sourceMap targetMap :
    Matrix2.Invertible Rational)
    (source_eq : source = Matrix2.Invertible.mul refinedSource sourceMap)
    (target_eq : target = Matrix2.Invertible.mul refinedTarget targetMap) :
    Matrix2.Invertible.mul refinedTarget.inverse refinedSource =
      Matrix2.Invertible.mul
        (Matrix2.Invertible.mul targetMap (Matrix2.Invertible.mul target.inverse source)) sourceMap.inverse := by
  apply Eq.symm
  rewrite [source_eq, target_eq, Matrix2.Invertible.inverse_product (by decide)]
  calc
    _ = Matrix2.Invertible.mul
        (Matrix2.Invertible.mul (Matrix2.Invertible.mul targetMap targetMap.inverse) refinedTarget.inverse)
        (Matrix2.Invertible.mul refinedSource (Matrix2.Invertible.mul sourceMap sourceMap.inverse)) := by
      repeat rewrite [Matrix2.Invertible.mul_assoc]
      rfl
    _ = _ := by
      rewrite [Matrix2.Invertible.mul_inverse (by decide), Matrix2.Invertible.mul_inverse (by decide),
        Matrix2.Invertible.identity_mul, Matrix2.Invertible.mul_identity]
      rfl

variable {parameter : Rational} {sourceForm targetForm refinedSourceForm refinedTargetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {refinedSourceChange : Pair.ParameterMap Rational refinedSourceForm.determinant parameter}
  {refinedTargetChange : Pair.ParameterMap Rational refinedTargetForm.determinant parameter}
  {sourceAxis targetAxis refinedSourceAxis refinedTargetAxis : Point Rational}
  {source : Frame sourceForm sourceChange sourceAxis} {target : Frame targetForm targetChange targetAxis}
  {refinedSource : Frame refinedSourceForm refinedSourceChange refinedSourceAxis}
  {refinedTarget : Frame refinedTargetForm refinedTargetChange refinedTargetAxis}

/-- Genuine changes of both retained frame charts conjugate their actual cached transition maps.

The two original transitions retain their own frames, inverse and product
caches. Actual chart isometries, transformed axes and original parameter
factors identify the coordinate maps. Their inverse/product readbacks then
derive the conjugation; no path, winding, cut or transition equality is an
input, and no inverse or frame is recomputed at runtime.
-/
theorem map_isometries (original : Transition source target) (refined : Transition refinedSource refinedTarget)
    (sourceMap targetMap : Matrix2.Invertible Rational)
    (sourceIsometry : Isometry sourceForm refinedSourceForm sourceMap)
    (targetIsometry : Isometry targetForm refinedTargetForm targetMap)
    (sourceAxis_eq : refinedSourceAxis = transform sourceMap.matrix sourceAxis)
    (targetAxis_eq : refinedTargetAxis = transform targetMap.matrix targetAxis)
    (sourceFactor : sourceChange.factor = refinedSourceChange.factor * sourceIsometry.factor)
    (targetFactor : targetChange.factor = refinedTargetChange.factor * targetIsometry.factor) :
    refined.map = Matrix2.Invertible.mul
      (Matrix2.Invertible.mul targetMap original.map) sourceMap.inverse := by
  have source_eq := source.map_isometry refinedSource sourceIsometry sourceAxis_eq sourceFactor
  have target_eq := target.map_isometry refinedTarget targetIsometry targetAxis_eq targetFactor
  have original_eq : original.map = Matrix2.Invertible.mul target.map.inverse source.map :=
    original.map_eq.trans (congrArg (fun inverse => Matrix2.Invertible.mul inverse source.map) original.inverse_eq)
  have refined_eq : refined.map = Matrix2.Invertible.mul refinedTarget.map.inverse refinedSource.map :=
    refined.map_eq.trans
      (congrArg (fun inverse => Matrix2.Invertible.mul inverse refinedSource.map) refined.inverse_eq)
  exact refined_eq.trans ((relative_product source.map target.map refinedSource.map refinedTarget.map
    sourceMap targetMap source_eq target_eq).trans
      (congrArg (fun map => Matrix2.Invertible.mul (Matrix2.Invertible.mul targetMap map) sourceMap.inverse)
        original_eq.symm))

end Purelib.Geometry.Plane.Metric.Gram.Frame.Transition

public section

namespace Purelib.Geometry.Plane.Metric.Gram.Frame

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- A finite scalar pullback identity isolates the original target parameter-square relation. -/
private theorem product_real (a b d u v w z f p x y : Rational) :
    (a * u + b * w) *
      ((a * u * u + 2 * b * u * w + d * w * w) * x +
        (a * u * v + b * (u * z + v * w) + d * w * z) * y) -
      p * (f * w) * (f * (u * z - v * w) * y) =
    (a * u * u + 2 * b * u * w + d * w * w) *
      ((a * u + b * w) * x + (a * v + b * z) * y) +
        (a * d - b * b - f * f * p) * w * (u * z - v * w) * y := by
  ring1

/-- A retained target frame gives the whole pullback-coordinate product for every supplied Jacobian matrix.

The source entries are the actual finite Gram pullback, with signed
factor equal to the target factor times the supplied determinant. The
identity remains valid for singular matrices; it assumes no source frame,
source positivity, inverse Jacobian or angular/source reading.
-/
theorem pullback_product {targetForm : Gram Rational} {parameter : Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (target : Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (map : Matrix2 Rational) (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform map ⟨1, 0⟩)).x,
      (transform target.map.matrix (transform map ⟨1, 0⟩)).y⟩ : Pair Rational parameter) *
      ⟨(targetForm.pullback map).matrix.a * vector.x + (targetForm.pullback map).matrix.b * vector.y,
        targetChange.factor * map.determinant * vector.y⟩ =
    Pair.scale (targetForm.pullback map).matrix.a
      ⟨(transform target.map.matrix (transform map vector)).x,
        (transform target.map.matrix (transform map vector)).y⟩ := by
  have parameterSquare := targetChange.parameter_eq.symm.trans targetForm.determinant_coordinate
  rewrite [target.first_axis_matrix]
  apply Pair.ext
  · simp only [Pair.mul_re, -eq_self, -iff_self]
    dsimp only [transform, Pair.scale, pullback, ofMatrix, Matrix2.mul, Matrix2.transpose, Matrix2.determinant]
    rewrite [targetForm.symmetric]
    have scalar := product_real targetForm.matrix.a targetForm.matrix.b targetForm.matrix.d
      map.a map.b map.c map.d targetChange.factor parameter vector.x vector.y
    have zero : targetForm.matrix.a * targetForm.matrix.d - targetForm.matrix.b * targetForm.matrix.b -
        targetChange.factor * targetChange.factor * parameter = 0 := by
      rewrite [parameterSquare]
      ring1
    rewrite [zero] at scalar
    convert scalar using 1 <;> ring1
  · simp only [Pair.mul_im, -eq_self, -iff_self]
    dsimp only [transform, Pair.scale, pullback, ofMatrix, Matrix2.mul, Matrix2.transpose, Matrix2.determinant]
    rewrite [targetForm.symmetric]
    ring1

/-- The actual source tangent frame and mapped first-axis frame multiply to the full mapped tangent frame.

Both retained forms, common-parameter maps and frames remain operands.
The genuine isometry and signed factor relation supply the whole-vector
identity; the original source first metric coefficient is retained as its
clearing factor. No winding, endpoint or source-output relation is supplied.
-/
theorem isometry_product
    {sourceForm targetForm : Gram Rational} {parameter : Rational}
    {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    {map : Matrix2.Invertible Rational}
    (source : Frame sourceForm sourceChange (⟨1, 0⟩ : Point Rational))
    (target : Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (isometry : Isometry sourceForm targetForm map)
    (factor_eq : sourceChange.factor = targetChange.factor * isometry.factor)
    (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform map.matrix ⟨1, 0⟩)).x,
      (transform target.map.matrix (transform map.matrix ⟨1, 0⟩)).y⟩ : Pair Rational parameter) *
      ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ =
    Pair.scale sourceForm.matrix.a
      ⟨(transform target.map.matrix (transform map.matrix vector)).x,
        (transform target.map.matrix (transform map.matrix vector)).y⟩ := by
  have metric : sourceForm.matrix = (targetForm.pullback map.matrix).matrix :=
    isometry.matrix_eq.trans (congrArg Gram.matrix isometry.pullback_eq)
  have actual := target.pullback_product map.matrix vector
  rewrite [source.first_axis_matrix, factor_eq, isometry.factor_eq, metric]
  dsimp only [transform] at actual ⊢
  simp only [Fraction.Field.zero_mul_direct, Fraction.Field.zero_add,
    -eq_self, -iff_self] at actual ⊢
  exact actual

/-- Genuine first variations of a metric pullback give the full derivative of its same frame-coordinate product.

The target frame, map, map variation and physical vector remain original
operands. The supplied symmetric metric variation and density variation
satisfy their actual determinant first-jet identity. The product rule retains
both pullback-metric variations and the signed determinant variation, and
holds for singular maps without a source frame or inverse.
-/
theorem pullback_product_derivative {targetForm : Gram Rational} {parameter : Rational}
    {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
    (target : Frame targetForm targetChange (⟨1, 0⟩ : Point Rational))
    (map mapDerivative formDerivative : Matrix2 Rational) (densityDerivative : Rational)
    (symmetric : formDerivative.c = formDerivative.b)
    (densityOriginal : formDerivative.a * targetForm.matrix.d + targetForm.matrix.a * formDerivative.d -
      2 * targetForm.matrix.b * formDerivative.b = 2 * targetChange.factor * densityDerivative * parameter)
    (vector vectorDerivative : Point Rational) :
  let source := targetForm.pullback map
  let sourceDerivative := targetForm.pullbackVariation map mapDerivative formDerivative
  let determinantDerivative := mapDerivative.a * map.d + map.a * mapDerivative.d -
    mapDerivative.b * map.c - map.b * mapDerivative.c
  let frameDerivative : Matrix2 Rational := ⟨formDerivative.a, formDerivative.b, 0, densityDerivative⟩
  let first := transform target.map.matrix (transform map (⟨1, 0⟩ : Point Rational))
  let firstBefore := transform frameDerivative (transform map (⟨1, 0⟩ : Point Rational))
  let firstAfter := transform target.map.matrix (transform mapDerivative (⟨1, 0⟩ : Point Rational))
  let firstDerivative : Point Rational := ⟨firstBefore.x + firstAfter.x, firstBefore.y + firstAfter.y⟩
  let relative : Pair Rational parameter :=
    ⟨source.matrix.a * vector.x + source.matrix.b * vector.y, targetChange.factor * map.determinant * vector.y⟩
  let relativeDerivative : Pair Rational parameter :=
    ⟨sourceDerivative.a * vector.x + source.matrix.a * vectorDerivative.x +
      sourceDerivative.b * vector.y + source.matrix.b * vectorDerivative.y,
      (densityDerivative * map.determinant + targetChange.factor * determinantDerivative) * vector.y +
        targetChange.factor * map.determinant * vectorDerivative.y⟩
  let mapped := transform map vector
  let mappedBefore := transform mapDerivative vector
  let mappedAfter := transform map vectorDerivative
  let mappedDerivative : Point Rational := ⟨mappedBefore.x + mappedAfter.x, mappedBefore.y + mappedAfter.y⟩
  let physical := transform target.map.matrix mapped
  let physicalBefore := transform frameDerivative mapped
  let physicalAfter := transform target.map.matrix mappedDerivative
  let physicalDerivative : Point Rational :=
    ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  (⟨firstDerivative.x, firstDerivative.y⟩ : Pair Rational parameter) * relative +
    (⟨first.x, first.y⟩ : Pair Rational parameter) * relativeDerivative =
      Pair.scale source.matrix.a (⟨physicalDerivative.x, physicalDerivative.y⟩ : Pair Rational parameter) +
        Pair.scale sourceDerivative.a ⟨physical.x, physical.y⟩ := by
  let source := targetForm.pullback map
  let sourceDerivative := targetForm.pullbackVariation map mapDerivative formDerivative
  let determinantDerivative := mapDerivative.a * map.d + map.a * mapDerivative.d -
    mapDerivative.b * map.c - map.b * mapDerivative.c
  let frameDerivative : Matrix2 Rational := ⟨formDerivative.a, formDerivative.b, 0, densityDerivative⟩
  let first := transform target.map.matrix (transform map (⟨1, 0⟩ : Point Rational))
  let firstBefore := transform frameDerivative (transform map (⟨1, 0⟩ : Point Rational))
  let firstAfter := transform target.map.matrix (transform mapDerivative (⟨1, 0⟩ : Point Rational))
  let firstDerivative : Point Rational := ⟨firstBefore.x + firstAfter.x, firstBefore.y + firstAfter.y⟩
  let relative : Pair Rational parameter :=
    ⟨source.matrix.a * vector.x + source.matrix.b * vector.y, targetChange.factor * map.determinant * vector.y⟩
  let relativeDerivative : Pair Rational parameter :=
    ⟨sourceDerivative.a * vector.x + source.matrix.a * vectorDerivative.x +
      sourceDerivative.b * vector.y + source.matrix.b * vectorDerivative.y,
      (densityDerivative * map.determinant + targetChange.factor * determinantDerivative) * vector.y +
        targetChange.factor * map.determinant * vectorDerivative.y⟩
  let mapped := transform map vector
  let mappedBefore := transform mapDerivative vector
  let mappedAfter := transform map vectorDerivative
  let mappedDerivative : Point Rational := ⟨mappedBefore.x + mappedAfter.x, mappedBefore.y + mappedAfter.y⟩
  let physical := transform target.map.matrix mapped
  let physicalBefore := transform frameDerivative mapped
  let physicalAfter := transform target.map.matrix mappedDerivative
  let physicalDerivative : Point Rational :=
    ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  change
  (⟨firstDerivative.x, firstDerivative.y⟩ : Pair Rational parameter) * relative +
    (⟨first.x, first.y⟩ : Pair Rational parameter) * relativeDerivative =
      Pair.scale source.matrix.a (⟨physicalDerivative.x, physicalDerivative.y⟩ : Pair Rational parameter) +
        Pair.scale sourceDerivative.a ⟨physical.x, physical.y⟩
  have parameterSquare := targetChange.parameter_eq.symm.trans targetForm.determinant_coordinate
  have normZero : targetForm.matrix.a * targetForm.matrix.d - targetForm.matrix.b * targetForm.matrix.b -
      targetChange.factor * targetChange.factor * parameter = 0 := by
    rewrite [parameterSquare]
    ring1
  have derivativeZero : formDerivative.a * targetForm.matrix.d + targetForm.matrix.a * formDerivative.d -
      2 * targetForm.matrix.b * formDerivative.b - 2 * targetChange.factor * densityDerivative * parameter = 0 := by
    rewrite [densityOriginal]
    ring1
  have actual :
  (⟨firstDerivative.x, firstDerivative.y⟩ : Pair Rational parameter) * relative +
    (⟨first.x, first.y⟩ : Pair Rational parameter) * relativeDerivative =
      Pair.scale source.matrix.a (⟨physicalDerivative.x, physicalDerivative.y⟩ : Pair Rational parameter) +
        Pair.scale sourceDerivative.a ⟨physical.x, physical.y⟩ +
        (⟨(formDerivative.a * targetForm.matrix.d + targetForm.matrix.a * formDerivative.d -
            2 * targetForm.matrix.b * formDerivative.b -
              2 * targetChange.factor * densityDerivative * parameter) * map.c * map.determinant * vector.y +
          (targetForm.matrix.a * targetForm.matrix.d - targetForm.matrix.b * targetForm.matrix.b -
            targetChange.factor * targetChange.factor * parameter) *
              (mapDerivative.c * map.determinant * vector.y + map.c * determinantDerivative * vector.y +
                map.c * map.determinant * vectorDerivative.y), 0⟩ : Pair Rational parameter) := by
    apply Pair.ext
    all_goals
      dsimp only [source, sourceDerivative, determinantDerivative, frameDerivative, first, firstBefore,
        firstAfter, firstDerivative, relative, relativeDerivative, mapped, mappedBefore, mappedAfter,
        mappedDerivative, physical, physicalBefore, physicalAfter, physicalDerivative]
      rewrite [target.first_axis_matrix]
      simp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im]
      dsimp only [transform, Pair.scale, pullback, ofMatrix, pullbackVariation,
        Matrix2.add, Matrix2.mul, Matrix2.transpose, Matrix2.determinant]
      rewrite [targetForm.symmetric, symmetric]
      ring1
  rewrite [normZero, derivativeZero] at actual
  exact actual.trans (by
    apply Pair.ext <;> simp only [Pair.add_re, Pair.add_im] <;> ring1)

variable {parameter : Rational} {form : Gram Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter}
  {sourceAxis targetAxis : Point Rational}

/-- Two retained axis frames factor the same vector through the original source quadrance.

The frames use the same original metric and common parameter map. Their
axes and cached matrices remain distinct; no equal-quadrance or unit-phase
hypothesis is needed.
-/
theorem coordinates_product (source : Frame form change sourceAxis)
    (target : Frame form change targetAxis) (vector : Point Rational) :
    (⟨(transform target.map.matrix sourceAxis).x,
      (transform target.map.matrix sourceAxis).y⟩ : Pair Rational parameter) *
        ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ =
      Pair.scale source.quadrance
        ⟨(transform target.map.matrix vector).x, (transform target.map.matrix vector).y⟩ := by
  rewrite [target.coordinates sourceAxis, source.coordinates vector, ← change.apply_mul,
    form.turn_compose, change.apply_scale, ← source.quadrance_eq, ← target.coordinates vector]
  rfl

/-- The constant coordinate multiplier between two retained frames of the same original metric.

Only the original target matrix, source axis and positive cached source
quadrance are read. Neither a frame nor an inverse matrix is constructed.
-/
def reexpression (source : Frame form change sourceAxis) (target : Frame form change targetAxis) :
    Pair Rational parameter :=
  Pair.scale source.quadrance⁻¹
    ⟨(transform target.map.matrix sourceAxis).x, (transform target.map.matrix sourceAxis).y⟩

/-- The retained constant multiplier gives the target coordinates of every same original vector. -/
theorem reexpression_value (source : Frame form change sourceAxis)
    (target : Frame form change targetAxis) (vector : Point Rational) :
    (⟨(transform target.map.matrix vector).x,
      (transform target.map.matrix vector).y⟩ : Pair Rational parameter) =
        reexpression source target *
          ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ := by
  symm
  change Pair.scale source.quadrance⁻¹ _ * _ = _
  rewrite [Pair.scale_mul, coordinates_product source target vector, Pair.scale_scale,
    Fraction.Field.inv_mul_cancel source.quadrance source.positive.ne', Pair.scale_one]
  rfl

/-- Reversing the two original frame readings gives the exact inverse coordinate multiplier. -/
theorem reexpression_inverse (source : Frame form change sourceAxis)
    (target : Frame form change targetAxis) :
    reexpression target source * reexpression source target = 1 := by
  dsimp only [reexpression]
  rewrite [Pair.scale_mul_scale, coordinates_product target source sourceAxis, source.axis_readback,
    Pair.scale_scale]
  apply Pair.ext
  · change (target.quadrance⁻¹ * source.quadrance⁻¹ * target.quadrance) * source.quadrance = 1
    calc
      _ = (source.quadrance⁻¹ * source.quadrance) * (target.quadrance⁻¹ * target.quadrance) := by ring1
      _ = 1 := by
        rewrite [Fraction.Field.inv_mul_cancel source.quadrance source.positive.ne',
          Fraction.Field.inv_mul_cancel target.quadrance target.positive.ne']
        rfl
  · change (target.quadrance⁻¹ * source.quadrance⁻¹ * target.quadrance) * 0 = 0
    ring1

/-- The same two positive quadrance caches give the actual squared coordinate multiplier. -/
theorem reexpression_norm (source : Frame form change sourceAxis) (target : Frame form change targetAxis) :
    (reexpression source target).re ^ 2 + parameter * (reexpression source target).im ^ 2 =
      target.quadrance / source.quadrance := by
  have paired := target.pairing sourceAxis sourceAxis
  have quadrance :
      (transform target.map.matrix sourceAxis).x ^ 2 +
        parameter * (transform target.map.matrix sourceAxis).y ^ 2 = target.quadrance * source.quadrance := by
    have original := paired.trans (congrArg (fun value => target.quadrance * value) source.quadrance_eq.symm)
    exact (show (transform target.map.matrix sourceAxis).x ^ 2 +
      parameter * (transform target.map.matrix sourceAxis).y ^ 2 =
        (transform target.map.matrix sourceAxis).x * (transform target.map.matrix sourceAxis).x +
          parameter * (transform target.map.matrix sourceAxis).y *
            (transform target.map.matrix sourceAxis).y by ring1).trans original
  dsimp only [reexpression, Pair.scale]
  calc
    _ = source.quadrance⁻¹ * source.quadrance⁻¹ *
        ((transform target.map.matrix sourceAxis).x ^ 2 +
          parameter * (transform target.map.matrix sourceAxis).y ^ 2) := by ring1
    _ = source.quadrance⁻¹ * source.quadrance⁻¹ * (target.quadrance * source.quadrance) :=
      congrArg (fun value => source.quadrance⁻¹ * source.quadrance⁻¹ * value) quadrance
    _ = (source.quadrance⁻¹ * source.quadrance) * (target.quadrance * source.quadrance⁻¹) := by ring1
    _ = target.quadrance / source.quadrance := by
      rewrite [Fraction.Field.inv_mul_cancel source.quadrance source.positive.ne',
        Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct]
      rfl

/-- The retained coordinate multiplier is nonzero, with no extra ray or metric premise. -/
theorem reexpression_nonzero (source : Frame form change sourceAxis) (target : Frame form change targetAxis) :
    reexpression source target ≠ 0 := by
  intro zero
  have actual := reexpression_norm source target
  rewrite [zero] at actual
  change (0 : Rational) ^ 2 + parameter * 0 ^ 2 = target.quadrance / source.quadrance at actual
  have positive := Fraction.Order.Field.div_pos_direct target.positive source.positive
  exact positive.ne' ((show (0 : Rational) ^ 2 + parameter * 0 ^ 2 = 0 by ring1).symm.trans actual).symm

section MappedCoordinates

open Purelib.Data.Rat.Fraction.Order

variable {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}

/-- The actual constant coordinate multiplier across a retained map between two original axis frames.

The original source quadrance, mapped source axis and target coordinate
matrix are the only data read. The supplied frames and map remain the
parents; no frame, inverse matrix or normalization is constructed.
-/
def mappedReexpression (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational) :
    Pair Rational parameter :=
  Pair.scale source.quadrance⁻¹
    ⟨(transform target.map.matrix (transform map.matrix sourceAxis)).x,
      (transform target.map.matrix (transform map.matrix sourceAxis)).y⟩

/-- Apply the original frame multiplier to a retained coframe coordinate point.

The actual map, original source and target frames, and supplied coordinates
determine the resulting point. Its coordinates are the real and imaginary
entries of the original quadratic-pair product.
-/
@[expose] def mappedCoordinates (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (coordinates : Point Rational) : Point Rational :=
  let product := mappedReexpression source target map * (⟨coordinates.x, coordinates.y⟩ : Pair Rational parameter)
  ⟨product.re, product.im⟩

/-- Internal full equation of the opaque mapped-coordinate multiplier. -/
private theorem mappedReexpression_eq (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational) :
    mappedReexpression source target map = Pair.scale source.quadrance⁻¹
      ⟨(transform target.map.matrix (transform map.matrix sourceAxis)).x,
        (transform target.map.matrix (transform map.matrix sourceAxis)).y⟩ := rfl

/-- The complete mapped multiplier reads precisely its original frame quadrance, matrices and axis operands. -/
theorem mappedReexpression_original (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational) :
    mappedReexpression source target map = Pair.scale source.quadrance⁻¹
      ⟨(transform target.map.matrix (transform map.matrix sourceAxis)).x,
        (transform target.map.matrix (transform map.matrix sourceAxis)).y⟩ :=
  mappedReexpression_eq source target map

/-- The same oriented chart isometry and retained common factors identify the complete original turn coordinates. -/
private theorem mapped_turn_coordinates (source : Frame sourceForm sourceChange sourceAxis)
    (_target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map)
    (factorOriginal : sourceChange.factor = targetChange.factor * isometry.factor) (vector : Point Rational) :
    (⟨(transform source.map.matrix vector).x,
      (transform source.map.matrix vector).y⟩ : Pair Rational parameter) =
      targetChange.apply (targetForm.turn (transform map.matrix sourceAxis) (transform map.matrix vector)) := by
  rewrite [source.coordinates, isometry.turn]
  apply Pair.ext
  · rfl
  · change sourceChange.factor * (sourceForm.turn sourceAxis vector).im =
      targetChange.factor * (isometry.factor * (sourceForm.turn sourceAxis vector).im)
    rewrite [factorOriginal]
    ring1

/-- Genuine chart isometry factors the two original frame coordinates through the same positive source quadrance. -/
private theorem mapped_coordinates_product (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map)
    (factorOriginal : sourceChange.factor = targetChange.factor * isometry.factor) (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform map.matrix sourceAxis)).x,
      (transform target.map.matrix (transform map.matrix sourceAxis)).y⟩ : Pair Rational parameter) *
      ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ =
      Pair.scale source.quadrance
        ⟨(transform target.map.matrix (transform map.matrix vector)).x,
          (transform target.map.matrix (transform map.matrix vector)).y⟩ := by
  rewrite [target.coordinates (transform map.matrix sourceAxis),
    mapped_turn_coordinates source target map isometry factorOriginal vector,
    ← targetChange.apply_mul, targetForm.turn_compose, targetChange.apply_scale,
    isometry.quadrance sourceAxis, ← source.quadrance_eq,
    ← target.coordinates (transform map.matrix vector)]
  rfl

/-- The retained multiplier reads the target frame of every actual mapped original vector.

The original isometry and its exact common-parameter factor relation derive
the full coordinate identity. The claim includes the entire supplied
vector family and supplies no path lift, endpoint meeting or winding.
-/
theorem mappedReexpression_value (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map)
    (factorOriginal : sourceChange.factor = targetChange.factor * isometry.factor) (vector : Point Rational) :
    (⟨(transform target.map.matrix (transform map.matrix vector)).x,
      (transform target.map.matrix (transform map.matrix vector)).y⟩ : Pair Rational parameter) =
      mappedReexpression source target map *
        ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩ := by
  symm
  rewrite [mappedReexpression_original, Pair.scale_mul,
    mapped_coordinates_product source target map isometry factorOriginal vector,
    Pair.scale_scale, Fraction.Field.inv_mul_cancel source.quadrance source.positive.ne', Pair.scale_one]
  rfl

/-- The actual mapped multiplier has the ratio of the two original positive frame quadrances as its squared norm. -/
theorem mappedReexpression_norm (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map) :
    (mappedReexpression source target map).re ^ 2 + parameter * (mappedReexpression source target map).im ^ 2 =
      target.quadrance / source.quadrance := by
  let vector := transform map.matrix sourceAxis
  have paired := target.pairing vector vector
  have quadrance : (transform target.map.matrix vector).x ^ 2 +
      parameter * (transform target.map.matrix vector).y ^ 2 = target.quadrance * source.quadrance := by
    have actual := paired.trans (congrArg (fun value => target.quadrance * value)
      ((isometry.quadrance sourceAxis).trans source.quadrance_eq.symm))
    exact (show (transform target.map.matrix vector).x ^ 2 +
      parameter * (transform target.map.matrix vector).y ^ 2 =
        (transform target.map.matrix vector).x * (transform target.map.matrix vector).x +
          parameter * (transform target.map.matrix vector).y * (transform target.map.matrix vector).y by
            ring1).trans actual
  rewrite [mappedReexpression_original]
  change (source.quadrance⁻¹ * (transform target.map.matrix vector).x) ^ 2 +
    parameter * (source.quadrance⁻¹ * (transform target.map.matrix vector).y) ^ 2 = _
  calc
    _ = source.quadrance⁻¹ * source.quadrance⁻¹ *
        ((transform target.map.matrix vector).x ^ 2 +
          parameter * (transform target.map.matrix vector).y ^ 2) := by ring1
    _ = source.quadrance⁻¹ * source.quadrance⁻¹ * (target.quadrance * source.quadrance) :=
      congrArg (fun value => source.quadrance⁻¹ * source.quadrance⁻¹ * value) quadrance
    _ = (source.quadrance⁻¹ * source.quadrance) * (target.quadrance * source.quadrance⁻¹) := by ring1
    _ = target.quadrance / source.quadrance := by
      rewrite [Fraction.Field.inv_mul_cancel source.quadrance source.positive.ne',
        Fraction.Field.one_mul, Fraction.Field.div_eq_mul_inv_direct]
      rfl

/-- The original positive quadrance ratio excludes zero for the retained mapped coordinate multiplier. -/
theorem mappedReexpression_nonzero (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map) : mappedReexpression source target map ≠ 0 := by
  intro zero
  have actual := mappedReexpression_norm source target map isometry
  rewrite [zero] at actual
  change (0 : Rational) ^ 2 + parameter * 0 ^ 2 = target.quadrance / source.quadrance at actual
  have positive := Field.div_pos_direct target.positive source.positive
  exact positive.ne' ((show (0 : Rational) ^ 2 + parameter * 0 ^ 2 = 0 by ring1).symm.trans actual).symm

/-- A nonzero coordinate point stays nonzero under its original oriented chart isometry.

The original frame quadrance gives a nonvanishing multiplier. Multiplication
in the same positive quadratic parameter preserves the nonzero coordinate
point, independently of the retained positive scale of its physical norm.
-/
theorem mappedCoordinates_nonzero (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map) (positive : 0 < parameter)
    (coordinates : Point Rational) (nonzero : coordinates ≠ ⟨0, 0⟩) :
    mappedCoordinates source target map coordinates ≠ ⟨0, 0⟩ := by
  let vector : Pair Rational parameter := ⟨coordinates.x, coordinates.y⟩
  have vectorNonzero : vector ≠ 0 := fun zero =>
    nonzero (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive (mappedReexpression source target map)
    vector (mappedReexpression_nonzero source target map isometry) vectorNonzero
  intro pointZero
  exact productNonzero (Pair.ext (congrArg Point.x pointZero) (congrArg Point.y pointZero))

variable {parameter : Rational} {firstForm middleForm lastForm : Gram Rational}
  {firstChange : Pair.ParameterMap Rational firstForm.determinant parameter}
  {middleChange : Pair.ParameterMap Rational middleForm.determinant parameter}
  {lastChange : Pair.ParameterMap Rational lastForm.determinant parameter}
  {firstAxis middleAxis lastAxis : Point Rational}

/-- Composing actual retained maps composes their original frame-coordinate multipliers.

The second retained isometry and its exact common-parameter factor relation
supply the whole-vector law. The first map remains an arbitrary original
invertible operand; neither map product nor frame is rebuilt as cached data.
-/
theorem mappedReexpression_compose (first : Frame firstForm firstChange firstAxis)
    (middle : Frame middleForm middleChange middleAxis) (last : Frame lastForm lastChange lastAxis)
    (before after : Matrix2.Invertible Rational) (isometry : Isometry middleForm lastForm after)
    (factorOriginal : middleChange.factor = lastChange.factor * isometry.factor) :
    mappedReexpression first last (Matrix2.Invertible.mul after before) =
      mappedReexpression middle last after * mappedReexpression first middle before := by
  have actual := mappedReexpression_value middle last after isometry factorOriginal
    (transform before.matrix firstAxis)
  have scaled := congrArg (Pair.scale first.quadrance⁻¹) actual
  rewrite [mappedReexpression_original first last (Matrix2.Invertible.mul after before),
    mappedReexpression_original first middle before, Pair.mul_scale]
  change Pair.scale first.quadrance⁻¹
    ⟨(transform last.map.matrix (transform (Matrix2.mul after.matrix before.matrix) firstAxis)).x,
      (transform last.map.matrix (transform (Matrix2.mul after.matrix before.matrix) firstAxis)).y⟩ = _
  rewrite [Point.Vector.transform_mul]
  exact scaled

/-- The same original frame and identity map have the unit coordinate multiplier. -/
theorem mappedReexpression_identity (frame : Frame firstForm firstChange firstAxis) :
    mappedReexpression frame frame (Matrix2.Invertible.identity (by decide)) = 1 := by
  rewrite [mappedReexpression_original]
  change Pair.scale frame.quadrance⁻¹
    ⟨(transform frame.map.matrix (transform Matrix2.identity firstAxis)).x,
      (transform frame.map.matrix (transform Matrix2.identity firstAxis)).y⟩ = 1
  rewrite [Point.Vector.transform_identity, frame.axis_readback]
  apply Pair.ext
  · change frame.quadrance⁻¹ * frame.quadrance = 1
    exact Fraction.Field.inv_mul_cancel frame.quadrance frame.positive.ne'
  · change frame.quadrance⁻¹ * 0 = 0
    ring1

/-- An actual retained inverse isometry gives the inverse original coordinate multiplier.

The supplied inverse cache is tied to the same original forward map, and
its own common-parameter equation retains the original endpoint forms.
The conclusion concerns actual multipliers, with no endpoint closing claim.
-/
theorem mappedReexpression_inverse (first : Frame firstForm firstChange firstAxis)
    (last : Frame lastForm lastChange lastAxis) (forward inverse : Matrix2.Invertible Rational)
    (inverseOriginal : inverse = forward.inverse) (isometry : Isometry lastForm firstForm inverse)
    (factorOriginal : lastChange.factor = firstChange.factor * isometry.factor) :
    mappedReexpression last first inverse * mappedReexpression first last forward = 1 := by
  have composed := mappedReexpression_compose first last first forward inverse isometry factorOriginal
  have product : Matrix2.Invertible.mul inverse forward = Matrix2.Invertible.identity (by decide) :=
    (congrArg (fun map => Matrix2.Invertible.mul map forward) inverseOriginal).trans
      (Matrix2.Invertible.inverse_mul (by decide) forward)
  rewrite [product, mappedReexpression_identity] at composed
  exact composed.symm

end MappedCoordinates

end Purelib.Geometry.Plane.Metric.Gram.Frame

namespace Purelib.Geometry.Plane.Metric.Gram.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational} {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {sourceAxis targetAxis : Point Rational}

/-- Act between two original metric frames using their retained target inverse matrix, scalar ratio and quadratic phase.

Both original forms, parameter maps and axes remain indices. The supplied
inverse is consumed literally; no frame, inverse, normalizer or rotation
factory is run by this numeric coordinate operation.
-/
def action (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (inverseTarget : Matrix2 Rational)
    (_inverse_eq : inverseTarget = target.map.inverse.matrix) (sourceScalar targetScalar : Rational)
    (phase : Pair Rational parameter) (vector : Point Rational) : Point Rational :=
  let coordinates := transform source.map.matrix vector
  let image := Pair.scale (targetScalar / sourceScalar) (phase * ⟨coordinates.x, coordinates.y⟩)
  transform inverseTarget (⟨image.re, image.im⟩ : Point Rational)

/-- The complete action factory retains exactly both original frames, the supplied inverse and scalar/phase operands. -/
theorem action_original (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (inverseTarget : Matrix2 Rational)
    (inverse_eq : inverseTarget = target.map.inverse.matrix) (sourceScalar targetScalar : Rational)
    (phase : Pair Rational parameter) (vector : Point Rational) :
    action source target inverseTarget inverse_eq sourceScalar targetScalar phase vector =
      let coordinates := transform source.map.matrix vector
      let image := Pair.scale (targetScalar / sourceScalar) (phase * ⟨coordinates.x, coordinates.y⟩)
      transform inverseTarget (⟨image.re, image.im⟩ : Point Rational) := by rfl

/-- The actual retained target frame recovers the same scaled quadratic product of the original source coordinates. -/
theorem action_coordinates (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (inverseTarget : Matrix2 Rational)
    (inverse_eq : inverseTarget = target.map.inverse.matrix) (sourceScalar targetScalar : Rational)
    (phase : Pair Rational parameter) (vector : Point Rational) :
    transform target.map.matrix (action source target inverseTarget inverse_eq sourceScalar targetScalar phase vector) =
      let coordinates := transform source.map.matrix vector
      let image := Pair.scale (targetScalar / sourceScalar) (phase * ⟨coordinates.x, coordinates.y⟩)
      (⟨image.re, image.im⟩ : Point Rational) := by
  cases inverse_eq
  dsimp only [action]
  exact Point.Vector.transform_after_inverse target.map _

/-- One original frame, unchanged nonzero scalar and unit phase retain the exact original initial vector. -/
theorem action_self (frame : Frame sourceForm sourceChange sourceAxis) (inverse : Matrix2 Rational)
    (inverse_eq : inverse = frame.map.inverse.matrix) (scalar : Rational) (nonzero : scalar ≠ 0)
    (vector : Point Rational) : action frame frame inverse inverse_eq scalar scalar 1 vector = vector := by
  have ratio : scalar / scalar = 1 :=
    (Fraction.Field.div_eq_mul_inv_direct _ _).trans (Fraction.Field.mul_inv_cancel scalar nonzero)
  cases inverse_eq
  dsimp only [action]
  rewrite [ratio, one_mul, Pair.scale_one]
  exact Point.Vector.transform_inverse_after frame.map vector

variable {middleForm : Gram Rational}
  {middleChange : Pair.ParameterMap Rational middleForm.determinant parameter}
  {middleAxis : Point Rational}

/-- Successive original frame actions compose by their actual scalar telescope and ordered quadratic phases.

The same retained middle inverse is canceled by the middle frame. No
quadrance equality, metric identification, field equation or new inverse
construction is assumed.
-/
theorem action_compose (source : Frame sourceForm sourceChange sourceAxis)
    (middle : Frame middleForm middleChange middleAxis) (target : Frame targetForm targetChange targetAxis)
    (inverseMiddle : Matrix2 Rational) (middle_eq : inverseMiddle = middle.map.inverse.matrix)
    (inverseTarget : Matrix2 Rational) (target_eq : inverseTarget = target.map.inverse.matrix)
    (sourceScalar middleScalar targetScalar : Rational)
    (source_nonzero : sourceScalar ≠ 0) (middle_nonzero : middleScalar ≠ 0)
    (firstPhase lastPhase : Pair Rational parameter) (vector : Point Rational) :
    action middle target inverseTarget target_eq middleScalar targetScalar lastPhase
      (action source middle inverseMiddle middle_eq sourceScalar middleScalar firstPhase vector) =
        action source target inverseTarget target_eq sourceScalar targetScalar (lastPhase * firstPhase) vector := by
  cases middle_eq
  dsimp only [action]
  rewrite [Point.Vector.transform_after_inverse]
  let coordinates : Pair Rational parameter :=
    ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩
  have ratio := Fraction.Compatibility.div_mul_div_telescope targetScalar middleScalar sourceScalar
    middle_nonzero source_nonzero
  have product : Pair.scale (targetScalar / middleScalar)
      (lastPhase * Pair.scale (middleScalar / sourceScalar) (firstPhase * coordinates)) =
      Pair.scale (targetScalar / sourceScalar) ((lastPhase * firstPhase) * coordinates) := by
    rewrite [Pair.mul_scale, Pair.scale_scale, ratio]
    exact congrArg (Pair.scale (targetScalar / sourceScalar)) (mul_assoc lastPhase firstPhase coordinates).symm
  exact congrArg (fun value : Pair Rational parameter =>
    transform inverseTarget (⟨value.re, value.im⟩ : Point Rational)) product

/-- Reversing the original frame/scalar endpoints and actual nonzero quadratic phase recovers the original vector. -/
theorem action_inverse (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis)
    (inverseSource : Matrix2 Rational) (source_eq : inverseSource = source.map.inverse.matrix)
    (inverseTarget : Matrix2 Rational) (target_eq : inverseTarget = target.map.inverse.matrix)
    (sourceScalar targetScalar : Rational) (source_nonzero : sourceScalar ≠ 0) (target_nonzero : targetScalar ≠ 0)
    (phase : Pair Rational parameter) (phase_nonzero : phase.norm ≠ 0) (vector : Point Rational) :
    action target source inverseSource source_eq targetScalar sourceScalar phase.inverse
      (action source target inverseTarget target_eq sourceScalar targetScalar phase vector) = vector := by
  have composed := action_compose source target source inverseTarget target_eq inverseSource source_eq
    sourceScalar targetScalar sourceScalar source_nonzero target_nonzero phase phase.inverse vector
  rewrite [Pair.inverse_mul phase phase_nonzero] at composed
  exact composed.trans (action_self source inverseSource source_eq sourceScalar source_nonzero vector)

/-- The actual frame action retains both original metric quadrance factors and the true scalar/phase scale. -/
theorem action_weighted_quadrance (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (inverseTarget : Matrix2 Rational)
    (target_eq : inverseTarget = target.map.inverse.matrix) (sourceScalar targetScalar : Rational)
    (phase : Pair Rational parameter) (vector : Point Rational) :
    target.quadrance * targetForm.quadrance
      (action source target inverseTarget target_eq sourceScalar targetScalar phase vector) =
        (targetScalar / sourceScalar) ^ 2 * phase.norm * source.quadrance * sourceForm.quadrance vector := by
  let image := action source target inverseTarget target_eq sourceScalar targetScalar phase vector
  let original : Pair Rational parameter :=
    ⟨(transform source.map.matrix vector).x, (transform source.map.matrix vector).y⟩
  have targetNorm : (⟨(transform target.map.matrix image).x,
      (transform target.map.matrix image).y⟩ : Pair Rational parameter).norm =
      target.quadrance * targetForm.quadrance image := target.pairing image image
  have sourceNorm : original.norm = source.quadrance * sourceForm.quadrance vector :=
    source.pairing vector vector
  have coordinates := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter))
    (action_coordinates source target inverseTarget target_eq sourceScalar targetScalar phase vector)
  have actual := congrArg (Pair.norm (radialSquare := parameter)) coordinates
  apply targetNorm.symm.trans
  apply actual.trans
  rewrite [Pair.norm_scale, Pair.norm_mul, sourceNorm]
  ring1

/-- Positive cached target quadrance gives the genuine metric scale between the two original forms.

Even a unit phase retains the normalizer-ratio square and the ratio of the
original frame quadrances. The result does not assume these quantities
cancel or that the two metrics are the same.
-/
theorem action_quadrance (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (inverseTarget : Matrix2 Rational)
    (target_eq : inverseTarget = target.map.inverse.matrix) (sourceScalar targetScalar : Rational)
    (phase : Pair Rational parameter) (vector : Point Rational) :
    targetForm.quadrance (action source target inverseTarget target_eq sourceScalar targetScalar phase vector) =
      (targetScalar / sourceScalar) ^ 2 * phase.norm * (source.quadrance / target.quadrance) *
        sourceForm.quadrance vector := by
  have weighted := action_weighted_quadrance source target inverseTarget target_eq
    sourceScalar targetScalar phase vector
  have cancelled := Fraction.Field.div_mul_cancel_of_ne source.quadrance target.quadrance target.positive.ne'
  apply Fraction.Field.mul_right_cancel_of_ne target.positive.ne'
  calc
    _ = (targetScalar / sourceScalar) ^ 2 * phase.norm * source.quadrance * sourceForm.quadrance vector :=
      (Fraction.Field.mul_comm _ _).trans weighted
    _ = (targetScalar / sourceScalar) ^ 2 * phase.norm *
        ((source.quadrance / target.quadrance) * target.quadrance) * sourceForm.quadrance vector :=
      congrArg (fun value : Rational =>
        (targetScalar / sourceScalar) ^ 2 * phase.norm * value * sourceForm.quadrance vector) cancelled.symm
    _ = _ := by ring1

open Purelib.Geometry.Rational.Plane
open Purelib.Data.Rat.Fraction.Order

/-- A retained oriented isometry preserves the actual turning coefficient in two positive common-parameter frames.

Both original axes, frames and their independent positive parameter maps
remain operands. Their parameter equations derive the multiplier relation;
the same constant multiplier acts on the true position and first variation.
No coefficient, endpoint, winding or source-output comparison is assumed.
-/
theorem isometry_turning (source : Frame sourceForm sourceChange sourceAxis)
    (target : Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Isometry sourceForm targetForm map) (parameterPositive : 0 < parameter)
    (sourcePositive : 0 < sourceChange.factor) (targetPositive : 0 < targetChange.factor)
    (position tangent : Point Rational) (positionNonzero : position ≠ ⟨0, 0⟩) :
    Turn.Differential.eta
      (⟨(transform target.map.matrix (transform map.matrix position)).x,
        (transform target.map.matrix (transform map.matrix position)).y⟩ : Pair Rational parameter)
      ⟨(transform target.map.matrix (transform map.matrix tangent)).x,
        (transform target.map.matrix (transform map.matrix tangent)).y⟩ =
      Turn.Differential.eta
        (⟨(transform source.map.matrix position).x,
          (transform source.map.matrix position).y⟩ : Pair Rational parameter)
        ⟨(transform source.map.matrix tangent).x, (transform source.map.matrix tangent).y⟩ := by
  have factors : sourceChange.factor = targetChange.factor * isometry.factor :=
    (congrArg Pair.ParameterMap.factor
      (isometry.parameterMap_compose_of_positive sourceChange targetChange
        parameterPositive sourcePositive targetPositive)).symm
  have sourceNonzero : (⟨(transform source.map.matrix position).x,
      (transform source.map.matrix position).y⟩ : Pair Rational parameter) ≠ 0 := by
    intro zero
    exact Point.Vector.transform_nonzero source.map position positionNonzero
      (Point.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  rewrite [mappedReexpression_value source target map isometry factors position,
    mappedReexpression_value source target map isometry factors tangent]
  exact Turn.Differential.multiply parameterPositive _ _ _
    (mappedReexpression_nonzero source target map isometry) sourceNonzero

end Purelib.Geometry.Plane.Metric.Gram.Frame
