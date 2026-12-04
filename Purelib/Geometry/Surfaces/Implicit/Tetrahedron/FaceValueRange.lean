module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.Geometry.Space.Tetrahedron.Quadratic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
public import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-!
# Value bounds on original implicit tetrahedron faces

The original vertex interpolation cancels the polynomial's linear
Taylor terms at each original barycentric point. Its remaining
error is bounded using the actual coordinate widths of that face.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (le_maximum maximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space
open Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A range for the original polynomial on one labeled face of the specified tetrahedron.

The support condition uses the original labels and original four
barycentric weights. This includes the whole tetrahedron when all
four labels are equal.
-/
public structure FaceValueRange (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    (labels : Fin 4 → Bool) (side : Bool) where
  /-- The computed interval for the values on the stated face. -/
  range : Bounds
  /-- The interval encloses the original equation at every supported position. -/
  contains : ∀ point : Barycentric, (∀ vertex, labels vertex ≠ side → point.weight vertex = 0) →
    range.Contains (spatialEval equation (point.position (box.tetrahedronVertices index)))

namespace FaceValueRange

/-- A range valid throughout the original face box is valid at all original positions of the face. -/
public def ofBox {equation : Sparse Rational 3} {box : Box} {index : Fin 6} {labels : Fin 4 → Bool}
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side})
    (saved : ValueRange equation (faceBox box index side seed)) : FaceValueRange equation box index labels side :=
  ⟨saved.range, faceRange_contains side seed saved⟩

/-- The original affine reading preserves addition of scalar readings. -/
private theorem affine_add (point : Barycentric) (left right : Fin 4 → Rational) :
    point.affine (fun vertex => left vertex + right vertex) = point.affine left + point.affine right := by
  unfold Barycentric.affine
  rw [← sumFin_add]
  apply sumFin_congr
  intro vertex
  ring1

/-- The original affine reading preserves subtraction of scalar readings. -/
private theorem affine_sub (point : Barycentric) (left right : Fin 4 → Rational) :
    point.affine (fun vertex => left vertex - right vertex) = point.affine left - point.affine right := by
  unfold Barycentric.affine
  rw [← sumFin_sub]
  apply sumFin_congr
  intro vertex
  ring1

/-- An affine reading of one constant at every original vertex is that constant. -/
private theorem affine_constant (point : Barycentric) (value : Rational) :
    point.affine (fun _ => value) = value := by
  unfold Barycentric.affine
  rw [sumFin_mul_right, point.total, one_mul]

/-- The weighted displacements from an affine reading itself cancel in the original sum. -/
private theorem affine_displacement_mul (point : Barycentric) (values : Fin 4 → Rational) (factor : Rational) :
    point.affine (fun vertex => (values vertex - point.affine values) * factor) = 0 := by
  let displacement := fun vertex => values vertex - point.affine values
  have cancel : point.affine displacement = 0 := by
    change point.affine (fun vertex => values vertex - point.affine values) = 0
    rw [affine_sub, affine_constant, sub_self]
  calc
    _ = point.affine displacement * factor := by
      unfold Barycentric.affine
      rw [← sumFin_mul_right]
      apply sumFin_congr
      intro vertex
      exact (mul_assoc _ _ _).symm
    _ = _ := by rw [cancel, zero_mul]

/-- The linear term of the polynomial's expansion around the barycentric location has zero affine reading. -/
private theorem affine_linear (point : Barycentric) (vertices : Fin 3 → Fin 4 → Rational)
    (gradient : Fin 3 → Rational) :
    point.affine (fun vertex => SecantRanges.coordinatePairing
      (fun axis => vertices axis vertex - point.affine (vertices axis)) gradient) = 0 := by
  let term := fun axis vertex => (vertices axis vertex - point.affine (vertices axis)) * gradient axis
  change point.affine (fun vertex => term 0 vertex + term 1 vertex + term 2 vertex) = 0
  rw [affine_add, affine_add]
  have zero (axis : Fin 3) : point.affine (term axis) = 0 :=
    affine_displacement_mul point (vertices axis) (gradient axis)
  rw [zero 0, zero 1, zero 2, zero_add, zero_add]

/-- The exact interpolation error equals the original weighted ambient affine remainders. -/
private theorem affine_remainders (equation : Sparse Rational 3) (point : Barycentric)
    (vertices : Fin 3 → Fin 4 → Rational) :
    let location := fun axis => point.affine (vertices axis)
    point.affine (fun vertex => equation.eval (fun axis => vertices axis vertex)) - equation.eval location =
      point.affine (fun vertex =>
        SecantRanges.affineError equation location (fun axis => vertices axis vertex)) := by
  dsimp only
  apply Eq.symm
  unfold SecantRanges.affineError
  rw [affine_sub, affine_sub, affine_constant, affine_linear]
  ring1

/-- The Taylor remainder allowance computed from the original face box and polynomial. -/
public def remainderBound (equation : Sparse Rational 3) (geometry : Box) : Rational :=
  let radius := maximum (fun axis => (geometry.axis axis).magnitude)
  let diameter := maximum (fun axis => (geometry.axis axis).width)
  let coefficient := equation.secantWidthCoefficient radius
  max 0 ((coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2)

/-- The original face charge is its secant coefficient sum times squared diameter, clamped at zero. -/
public theorem remainderBound_eq (equation : Sparse Rational 3) (geometry : Box) :
    remainderBound equation geometry =
      let radius := maximum (fun axis => (geometry.axis axis).magnitude)
      let diameter := maximum (fun axis => (geometry.axis axis).width)
      let coefficient := equation.secantWidthCoefficient radius
      max 0 ((coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2) := (rfl)

/-- The symmetric interval around zero using the finite quadratic error allowance. -/
private def remainderBounds (equation : Sparse Rational 3) (geometry : Box) : Bounds :=
  let residual := remainderBound equation geometry
  have nonnegative : 0 ≤ residual := Basic.le_max_left _ _
  ⟨-residual, residual, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (neg_zero)).trans nonnegative⟩

/-- Each original ambient remainder between two points of the face box belongs to the computed allowance. -/
private theorem remainder_contains (equation : Sparse Rational 3) (geometry : Box)
    {first last : Fin 3 → Rational} (firstInside : geometry.Contains first) (lastInside : geometry.Contains last) :
    (remainderBounds equation geometry).Contains (SecantRanges.affineError equation first last) := by
  let width := maximum (fun axis => (geometry.axis axis).width)
  have widths (axis : Fin 3) : (geometry.axis axis).width ≤ width := le_maximum _ axis
  let radius := maximum (fun axis => (geometry.axis axis).magnitude)
  have magnitudes (axis : Fin 3) : (geometry.axis axis).magnitude ≤ radius := le_maximum _ axis
  have gaps (axis : Fin 3) : Fraction.abs (last axis - first axis) ≤ width :=
    ((geometry.axis axis).abs_sub_le_width (lastInside axis) (firstInside axis)).trans (widths axis)
  have calculated := SecantRanges.abs_affineError_le_of_gaps equation firstInside lastInside magnitudes gaps
  have paid : Fraction.abs (SecantRanges.affineError equation first last) ≤ remainderBound equation geometry :=
    calculated.trans (Basic.le_max_right _ _)
  have positive := (Basic.le_max_left _ _).trans paid
  have negative := (Basic.le_max_right _ _).trans paid
  exact ⟨(Arithmetic.neg_le_neg_direct negative).trans_eq (neg_neg _), positive⟩

/-- The exact affine interpolation residual lies in the symmetric quadratic allowance.

Only vertices carrying nonzero original weight need to lie in the
allowance box. Exact original polynomial samples and barycentric
cancellation of the linear terms give the claimed enclosure.
-/
private theorem interpolationResidual_mem (equation : Sparse Rational 3) (box geometry : Box)
    (index : Fin 6) (point : Barycentric) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (pointInside : geometry.Contains (fun axis => point.affine (box.tetrahedronCoordinate index axis)))
    (vertexInside : ∀ vertex, point.weight vertex ≠ 0 →
      geometry.Contains (fun axis => box.tetrahedronCoordinate index axis vertex)) :
    (remainderBounds equation geometry).Contains
      (point.affine values - spatialEval equation (point.position (box.tetrahedronVertices index))) := by
  let vertices := box.tetrahedronCoordinate index
  let location := fun axis => point.affine (vertices axis)
  let remainderAt := fun vertex => SecantRanges.affineError equation location (fun axis => vertices axis vertex)
  have retained (vertex : Fin 4) :
      values vertex = equation.eval (fun axis => vertices axis vertex) := by
    rw [readback, box.tetrahedronVertices_eq]
    exact spatialEval_coordinates equation (fun axis => vertices axis vertex)
  have affineRead := sumFin_congr
    (fun vertex => congrArg (fun value => point.weight vertex * value) (retained vertex))
  have cancellation : point.affine values - equation.eval location = point.affine remainderAt := by
    refine (congrArg (fun value => value - equation.eval location) affineRead).trans ?_
    exact affine_remainders equation point vertices
  rw [box.tetrahedron_position_eq, spatialEval_coordinates equation location, cancellation]
  exact point.affine_mem _ (fun vertex nonzero => remainder_contains equation geometry pointInside
    (vertexInside vertex nonzero))

/-- Bound the actual difference between the cached vertex interpolant and the polynomial at the same point. -/
public theorem abs_interpolationResidual_le (equation : Sparse Rational 3) (box : Box)
    (index : Fin 6) (point : Barycentric) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex)) :
    Fraction.abs (point.affine values - spatialEval equation (point.position (box.tetrahedronVertices index))) ≤
      remainderBound equation box := by
  have errors := interpolationResidual_mem equation box box index point values readback
    (box.tetrahedron_contains index point) (fun vertex _ axis => box.tetrahedronCoordinate_contains index axis vertex)
  exact Basic.max_le errors.2 ((Arithmetic.neg_le_neg_direct errors.1).trans_eq (neg_neg _))

/-- Enclose the original polynomial on the face using the original vertex values and a quadratic remainder.

Each face endpoint reads the same retained vertex cache. The allowance
uses the signed face's own coordinate box. The pointwise proof cancels
the first-order terms with the original barycentric weights.
-/
public def ofInterpolation {equation : Sparse Rational 3} {box : Box} {index : Fin 6} {labels : Fin 4 → Bool}
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex)) :
    FaceValueRange equation box index labels side := by
  let geometry := faceBox box index side seed
  let hull := Barycentric.faceBounds values labels side seed.val seed.property
  let remainder := remainderBounds equation geometry
  refine ⟨Interval.Arithmetic.sub hull remainder, ?_⟩
  intro point outside
  let vertices := box.tetrahedronCoordinate index
  let location := fun axis => point.affine (vertices axis)
  let residual := point.affine values - spatialEval equation (point.position (box.tetrahedronVertices index))
  have pointInside : geometry.Contains location := by
    intro axis
    change ((faceBox box index side seed).axis axis).Contains (location axis)
    rw [faceBox_axis]
    exact point.faceBounds_affine (vertices axis) labels side seed.val seed.property outside
  have vertexInside (vertex : Fin 4) (nonzero : point.weight vertex ≠ 0) :
      geometry.Contains (fun axis => vertices axis vertex) := by
    have onFace : labels vertex = side := by
      by_cases onFace : labels vertex = side
      · exact onFace
      · exact (nonzero (outside vertex onFace)).elim
    intro axis
    change ((faceBox box index side seed).axis axis).Contains (vertices axis vertex)
    rw [faceBox_axis]
    exact Barycentric.faceBounds_vertex (vertices axis) labels side seed.val seed.property vertex onFace
  have interpolated := point.faceBounds_affine values labels side seed.val seed.property outside
  have errors : remainder.Contains residual :=
    interpolationResidual_mem equation box geometry index point values readback pointInside vertexInside
  have restore : point.affine values - residual =
      spatialEval equation (point.position (box.tetrahedronVertices index)) := by
    dsimp only [residual]
    ring1
  rw [← restore]
  exact Interval.Arithmetic.sub_contains interpolated errors

/-- Use an exact quadratic coefficient reading to bound the original polynomial on its labeled face.

The equality identifies the original sparse equation at each original
tetrahedron position with the supplied ordered quadratic coefficients.
The selected face keeps only coefficients whose two indices are on it.
-/
public def ofQuadratic {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    {labels : Fin 4 → Bool} (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side})
    (coefficients : Fin 4 → Fin 4 → Rational)
    (readback : ∀ point : Barycentric, spatialEval equation (point.position (box.tetrahedronVertices index)) =
      point.quadratic coefficients) :
    FaceValueRange equation box index labels side :=
  ⟨Barycentric.faceQuadraticBounds coefficients labels side seed.val seed.property, fun point outside =>
    (readback point).symm ▸ point.faceQuadraticBounds_contains coefficients labels side seed.val seed.property outside⟩

/-- A checker that can enclose the original equation on a labeled tetrahedron face.

The finite face calculation returns an enclosure with a pointwise
certificate for that same equation and the exact original face.
-/
public abbrev Fallback (equation : Sparse Rational 3) :=
  (box : Box) → (index : Fin 6) → {labels : Fin 4 → Bool} → (side : Bool) →
    { vertex : Fin 4 // labels vertex = side } → FaceValueRange equation box index labels side

set_option genInjectivity false in
/-- The original face enclosures in their order of attempted refinement.

An unsigned box triggers interpolation. A supplied fallback runs only
when both earlier intervals include zero. Each computed enclosure is kept
for diagnosis.
-/
public structure Attempt (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    {labels : Fin 4 → Bool} (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) where
  /-- The exact original value range over the enclosing face box. -/
  coarse : ValueRange equation (faceBox box index side seed)
  /-- The range computed from the original face's vertex interpolation, when attempted. -/
  interpolation : Option (FaceValueRange equation box index labels side)
  /-- The approved fallback's enclosure, when the earlier intervals include zero. -/
  fallback : Option (FaceValueRange equation box index labels side)

namespace Attempt

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
  {labels : Fin 4 → Bool} {side : Bool} {seed : {vertex : Fin 4 // labels vertex = side}}

/-- Read the last attempted enclosure of the original face. -/
public def range (attempt : Attempt equation box index side seed) : Bounds :=
  match attempt.fallback with
  | some saved => saved.range
  | none =>
    match attempt.interpolation with
    | none => attempt.coarse.range
    | some saved => saved.range

/-- The selected interval encloses the original equation value on the labeled face. -/
public theorem contains (attempt : Attempt equation box index side seed) (point : Barycentric)
    (support : ∀ vertex, labels vertex ≠ side → point.weight vertex = 0) :
    attempt.range.Contains (spatialEval equation (point.position (box.tetrahedronVertices index))) := by
  unfold range
  split
  · rename_i saved _
    exact saved.contains point support
  · split
    · exact faceRange_contains side seed attempt.coarse point support
    · rename_i saved _
      exact saved.contains point support

/-- Enclose the original face by its box, then its vertex interpolation, and finally the supplied fallback. -/
public def inspect (equation : Sparse Rational 3) (box : Box) (index : Fin 6) {labels : Fin 4 → Bool}
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (fallback : Option (Fallback equation) := none) : Attempt equation box index side seed :=
  let coarse := ValueRange.ofEquation equation (faceBox box index side seed)
  match StrictSign.check coarse.range with
  | .signed _ => ⟨coarse, none, none⟩
  | .possible _ =>
    let interpolation := FaceValueRange.ofInterpolation side seed values readback
    let extra := fallback.bind fun enclose =>
      match StrictSign.check interpolation.range with
      | .signed _ => none
      | .possible _ => some (enclose box index side seed)
    ⟨coarse, some interpolation, extra⟩

/-- The selected ordinary attempt has a strict interval whenever interpolation itself has one. -/
private theorem inspect_signed_of_interpolation
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (fallback : Option (Fallback equation))
    (sign : StrictSign (FaceValueRange.ofInterpolation side seed values readback).range) :
    Nonempty (StrictSign (inspect equation box index side seed values readback fallback).range) := by
  dsimp only [inspect]
  split
  · rename_i previous _
    exact ⟨previous⟩
  · cases fallback with
    | none => exact ⟨sign⟩
    | some enclose =>
      dsimp only [Option.bind]
      split
      · exact ⟨sign⟩
      · rename_i zero _
        exact (sign.ne_zero zero rfl).elim

/-- The selected face interval contains the original reading at its original seed vertex. -/
private theorem contains_seed (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side})
    (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (attempt : Attempt equation box index side seed) : attempt.range.Contains (values seed.val) := by
  let vertex := Barycentric.vertex seed.val
  have contained := attempt.contains vertex (fun slot off => by
    rw [Barycentric.vertex_weight]
    exact ite_eq_right (fun same : slot = seed.val => off (same.symm ▸ seed.property)))
  rw [Barycentric.vertex_position, ← readback seed.val] at contained
  exact contained

/-- The ordinary face checker accepts a positive vertex margin above its original interpolation allowance. -/
public theorem inspect_positive
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (fallback : Option (Fallback equation))
    (margin : ∀ vertex, labels vertex = side →
      FaceValueRange.remainderBound equation (faceBox box index side seed) < values vertex) :
    0 < (inspect equation box index side seed values readback fallback).range.lower := by
  let hull := Barycentric.faceBounds values labels side seed.val seed.property
  obtain ⟨original, onFace, same⟩ := Barycentric.faceBounds_lower_attained values labels side seed.val seed.property
  have interpolationPositive : 0 < (FaceValueRange.ofInterpolation side seed values readback).range.lower := by
    change 0 < hull.lower - FaceValueRange.remainderBound equation (faceBox box index side seed)
    rw [same]
    exact Arithmetic.sub_pos_direct (margin original onFace)
  obtain ⟨choice⟩ := inspect_signed_of_interpolation side seed values readback fallback
    (.positive interpolationPositive)
  cases choice with
  | positive lower => exact lower
  | negative upper =>
    have seedPositive := (Basic.le_max_left _ _).trans_lt (margin seed.val seed.property)
    have sample := contains_seed side seed values readback
      (inspect equation box index side seed values readback fallback)
    exact (upper.2 (seedPositive.le.trans sample.2)).elim

/-- The ordinary face checker accepts a negative vertex margin beyond its original interpolation allowance. -/
public theorem inspect_negative
    (side : Bool) (seed : {vertex : Fin 4 // labels vertex = side}) (values : Fin 4 → Rational)
    (readback : ∀ vertex, values vertex = spatialEval equation (box.tetrahedronVertices index vertex))
    (fallback : Option (Fallback equation))
    (margin : ∀ vertex, labels vertex = side →
      values vertex < -FaceValueRange.remainderBound equation (faceBox box index side seed)) :
    (inspect equation box index side seed values readback fallback).range.upper < 0 := by
  let hull := Barycentric.faceBounds values labels side seed.val seed.property
  obtain ⟨original, onFace, same⟩ := Barycentric.faceBounds_upper_attained values labels side seed.val seed.property
  have interpolationNegative : (FaceValueRange.ofInterpolation side seed values readback).range.upper < 0 := by
    change hull.upper - -FaceValueRange.remainderBound equation (faceBox box index side seed) < 0
    rw [same]
    exact Arithmetic.sub_neg_direct (margin original onFace)
  obtain ⟨choice⟩ := inspect_signed_of_interpolation side seed values readback fallback
    (.negative interpolationNegative)
  cases choice with
  | negative upper => exact upper
  | positive lower =>
    have seedNegative : values seed.val < 0 :=
      (margin seed.val seed.property).trans_le
        ((Arithmetic.neg_le_neg_direct (Basic.le_max_left _ _)).trans_eq neg_zero)
    have sample := contains_seed side seed values readback
      (inspect equation box index side seed values readback fallback)
    exact (lower.2 (sample.1.trans seedNegative.le)).elim

end Attempt

end FaceValueRange

end Purelib.Geometry.Surfaces.Implicit
