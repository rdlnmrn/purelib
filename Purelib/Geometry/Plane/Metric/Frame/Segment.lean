module
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector

public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Triangles.Metric
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Algebra.Quadratic.Pair.Scale

/-!
# Retained frame-corner segments and their original scans

An original oriented metric frame acts on the two actual rays of a retained
triangle corner. Their genuine determinants derive quantitative affine
clearance for the same supplied endpoint and edge caches. The resulting
comparison is independently scanned; no corner turn or winding is supplied.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {parameter : Rational} {form sourceForm : Gram Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter} {axis a b c : Point Rational}

/-- An actual oriented frame preserves the positive geometric order of the same original triangle corner rays.

The source triangle form and the frame's metric form can differ. The
original dissection supplies actual ray orientation and the retained
frame supplies its positive matrix determinant; neither is replaced.
-/
theorem corner_orientation (frame : Frame form change axis) (triangle : Dissection sourceForm a b c)
    (position : Fin 3) (left right : Point Rational)
    (left_eq : left = triangle.edgeVectorAt position) (right_eq : right = triangle.rightVectorAt position) :
    let first := Point.Vector.transform frame.map.matrix left
    let last := Point.Vector.transform frame.map.matrix right
    0 < first.x * last.y - first.y * last.x := by
  have rays := (triangle.edge_orientation position).trans_eq
    (congrArg₂ Point.Determinant.positionDeterminant left_eq right_eq).symm
  have original := Arithmetic.mul_pos_direct frame.oriented rays
  have actual := original.trans_eq (Point.Vector.transform_determinant frame.map.matrix left right).symm
  exact actual.trans_eq (by dsimp only [Point.Determinant.positionDeterminant]; ring1)

/-- Derive an original independent corner comparison from the same frame, triangle and supplied endpoint/edge caches.

Both original ray caches are bound to their actual dissection position.
The supplied endpoint and edge readbacks then transport genuine frame
orientation to the original constant-cofactor clearance constructor.
The actual edge is passed unchanged to the scanner and is never rebuilt.
-/
def comparisonOfCorner (positive : 0 < parameter) (frame : Frame form change axis)
    (triangle : Dissection sourceForm a b c) (position : Fin 3) (left right : Point Rational)
    (left_eq : left = triangle.edgeVectorAt position) (right_eq : right = triangle.rightVectorAt position)
    (first last : Canonical)
    (first_eq : first = (let target := Point.Vector.transform frame.map.matrix left
      (⟨target.x, target.y⟩ : Canonical)))
    (last_eq : last = (let target := Point.Vector.transform frame.map.matrix right
      (⟨target.x, target.y⟩ : Canonical)))
    (edge : PolynomialEdge) (original : edge = Gaussian.Path.Segment.segment coordinatePolynomial first last) :
    Comparison edge parameter :=
  let oriented : 0 < first.re * last.im - first.im * last.re :=
    (corner_orientation frame triangle position left right left_eq right_eq).trans_eq
      (congrArg₂ (fun start finish : Canonical => start.re * finish.im - start.im * finish.re)
        first_eq last_eq).symm
  Comparison.ofSegmentEdge positive edge first last original oriented.ne'

section AffineReading

open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Plane.Point.Vector (transform)

/-- An affine scan in an original oriented frame reads the same transported metric sector.

The supplied comparison retains its original edge, cover and endpoint
normalizations. Positive whole-path scaling and the actual frame action
identify its full lifted turn from the original two rays and their
positive oriented determinant; no replacement scan is constructed.
-/
theorem affine_turn {form : Gram Rational} {parameter : Rational}
    {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}
    (positive : form.Positive) (targetPositive : 0 < parameter) (changePositive : 0 < change.factor)
    (frame : Frame form change axis) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩)
    (oriented : 0 < Point.Determinant.positionDeterminant left right)
    (factor : Rational) (factorPositive : 0 < factor) {edge : PolynomialEdge}
    (comparison : Comparison edge parameter) (start : edge.start = 0) (stop : edge.stop = 1)
    (value : ∀ time, Path.value edge parameter time =
      let first := transform frame.map.matrix left
      let last := transform frame.map.matrix right
      Pair.scale factor ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    comparison.traversal.turn = Lifted.transport change changePositive targetPositive
      (Lifted.positiveTurn positive.2 (form.direction positive left right leftNonzero rightNonzero)) := by
  let first := transform frame.map.matrix left
  let last := transform frame.map.matrix right
  let before : Canonical := ⟨factor * first.x, factor * first.y⟩
  let after : Canonical := ⟨factor * last.x, factor * last.y⟩
  have real (time : Rational) : edge.realPart.eval time = before.re + time * (after.re - before.re) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.re) (value time)
    exact actual.trans (by dsimp only [before, after, Pair.scale]; ring1)
  have imaginary (time : Rational) : edge.imagPart.eval time = before.im + time * (after.im - before.im) := by
    have actual := congrArg (fun value : Pair Rational parameter => value.im) (value time)
    exact actual.trans (by dsimp only [before, after, Pair.scale]; ring1)
  have determinant := Point.Vector.transform_determinant frame.map.matrix left right
  have targetOrientation : 0 < before.re * after.im - before.im * after.re := by
    have original := Arithmetic.mul_pos_direct frame.oriented oriented
    have image := original.trans_eq determinant.symm
    have paid := Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos factorPositive.ne') image
    exact paid.trans_eq (by dsimp only [before, after, Point.Determinant.positionDeterminant]; ring1)
  have sector := Comparison.turn_of_affine edge before after real imaginary start stop comparison targetOrientation
  let raw : Pair Rational parameter :=
    (⟨first.x, first.y⟩ : Pair Rational parameter).conjugate * ⟨last.x, last.y⟩
  have rawNonzero : raw ≠ 0 := frame.turn_coordinates_nonzero positive left right leftNonzero rightNonzero
  have lower : comparison.interval.lower = 0 := comparison.start_eq.trans start
  have upper : comparison.interval.upper = 1 := comparison.stop_eq.trans stop
  have firstValue : Path.value edge parameter comparison.interval.lower = Pair.scale factor ⟨first.x, first.y⟩ := by
    rewrite [lower, value]
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  have lastValue : Path.value edge parameter comparison.interval.upper = Pair.scale factor ⟨last.x, last.y⟩ := by
    rewrite [upper, value]
    apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  have product : (Path.value edge parameter comparison.interval.lower).conjugate *
      Path.value edge parameter comparison.interval.upper = Pair.scale (factor ^ 2) raw := by
    rewrite [firstValue, lastValue]
    apply Pair.ext <;> dsimp only [raw, Pair.scale, Pair.mul_re, Pair.mul_im, Pair.conjugate] <;> ring1
  have actualNonzero : (Path.value edge parameter comparison.interval.lower).conjugate *
      Path.value edge parameter comparison.interval.upper ≠ 0 := by
    rewrite [product]
    exact Direction.scale_nonzero _ (Arithmetic.exact_rational_sq_pos factorPositive.ne') raw rawNonzero
  have relative := comparison.traversal.initial.relative_direction comparison.traversal.terminal
    comparison.traversal.positive actualNonzero
  have normalized : Direction.ofPair
      ((Path.value edge parameter comparison.interval.lower).conjugate *
        Path.value edge parameter comparison.interval.upper) actualNonzero = Direction.ofPair raw rawNonzero :=
    ((Direction.ofPair_eq_iff _ _ _ _).mpr
      ⟨factor ^ 2, Arithmetic.exact_rational_sq_pos factorPositive.ne', product⟩).symm
  have directions := frame.direction_coordinates positive left right leftNonzero rightNonzero
  exact sector.trans ((congrArg (Lifted.positiveTurn comparison.traversal.positive)
    (relative.trans (normalized.trans directions.symm))).trans
      (Lifted.transport_positiveTurn change changePositive positive.2 targetPositive _).symm)

end AffineReading

end Purelib.Geometry.Plane.Metric.Gram.Frame

public section

namespace Purelib.Geometry.Plane.Metric.Gram.Frame

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- A retained affine ray scan has its genuine metric turn under arbitrary pointwise positive clearings.

The original comparison, cover and normalization samples remain unchanged.
The clearing is required positive only on that same actual interval; its
two endpoint factors and every intermediate sample are retained separately.
Sector order derives the full lift without a reference scan or uniform floor.
-/
theorem affine_turn_of_positive_scale {form : Gram Rational} {parameter : Rational}
    {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}
    (positive : form.Positive) (targetPositive : 0 < parameter) (changePositive : 0 < change.factor)
    (frame : Frame form change axis) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩)
    (oriented : 0 < Point.Determinant.positionDeterminant left right)
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (start : edge.start = 0) (stop : edge.stop = 1) (factor : Rational → Rational)
    (factorPositive : ∀ time, comparison.interval.Contains time → 0 < factor time)
    (value : ∀ time, comparison.interval.Contains time → Path.value edge parameter time =
      let first := transform frame.map.matrix left
      let last := transform frame.map.matrix right
      Pair.scale (factor time) ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩) :
    comparison.traversal.turn = Lifted.transport change changePositive targetPositive
      (Lifted.positiveTurn positive.2 (form.direction positive left right leftNonzero rightNonzero)) := by
  let first := transform frame.map.matrix left
  let last := transform frame.map.matrix right
  let before : Pair Rational parameter := ⟨first.x, first.y⟩
  let after : Pair Rational parameter := ⟨last.x, last.y⟩
  have lower : comparison.interval.lower = 0 := comparison.start_eq.trans start
  have upper : comparison.interval.upper = 1 := comparison.stop_eq.trans stop
  have lowerInside : comparison.interval.Contains comparison.interval.lower :=
    ⟨Basic.le_refl _, comparison.interval.valid⟩
  have upperInside : comparison.interval.Contains comparison.interval.upper :=
    ⟨comparison.interval.valid, Basic.le_refl _⟩
  have firstValue : Path.value edge parameter comparison.interval.lower =
      Pair.scale (factor comparison.interval.lower) before :=
    (value _ lowerInside).trans (by
      rewrite [lower]
      apply Pair.ext <;> dsimp only [before, first, last, Pair.scale] <;> ring1)
  have lastValue : Path.value edge parameter comparison.interval.upper =
      Pair.scale (factor comparison.interval.upper) after :=
    (value _ upperInside).trans (by
      rewrite [upper]
      apply Pair.ext <;> dsimp only [after, first, last, Pair.scale] <;> ring1)
  have orientedImage : 0 < before.re * after.im - before.im * after.re := by
    have image := (Arithmetic.mul_pos_direct frame.oriented oriented).trans_eq
      (Point.Vector.transform_determinant frame.map.matrix left right).symm
    exact image.trans_eq (by
      dsimp only [Point.Determinant.positionDeterminant, before, after, first, last]
      ring1)
  have sector : Path.SectorSteps edge comparison.interval comparison.traversal.initial.direction :=
    Path.SectorSteps.of_scaled_segment comparison.traversal.initial before after
    (factor comparison.interval.lower) (factorPositive _ lowerInside) firstValue orientedImage
    (fun time => time) factor factorPositive value
    (fun time inside => lower ▸ inside.1) (fun _ _ _ _ ordered => ordered)
  have actual := comparison.traversal.turn_of_sector
    (show comparison.interval.lower < comparison.interval.upper by rewrite [lower, upper]; decide) sector
  let raw : Pair Rational parameter := before.conjugate * after
  have rawNonzero : raw ≠ 0 := frame.turn_coordinates_nonzero positive left right leftNonzero rightNonzero
  have product : (Path.value edge parameter comparison.interval.lower).conjugate *
      Path.value edge parameter comparison.interval.upper =
        Pair.scale (factor comparison.interval.lower * factor comparison.interval.upper) raw := by
    rewrite [firstValue, lastValue]
    apply Pair.ext <;> dsimp only [raw, Pair.scale, Pair.mul_re, Pair.mul_im, Pair.conjugate] <;> ring1
  have productPositive := Arithmetic.mul_pos_direct (factorPositive _ lowerInside) (factorPositive _ upperInside)
  have actualNonzero : (Path.value edge parameter comparison.interval.lower).conjugate *
      Path.value edge parameter comparison.interval.upper ≠ 0 := by
    rewrite [product]
    exact Direction.scale_nonzero _ productPositive raw rawNonzero
  have relative := comparison.traversal.initial.relative_direction comparison.traversal.terminal
    comparison.traversal.positive actualNonzero
  have normalized : Direction.ofPair
      ((Path.value edge parameter comparison.interval.lower).conjugate *
        Path.value edge parameter comparison.interval.upper) actualNonzero = Direction.ofPair raw rawNonzero :=
    ((Direction.ofPair_eq_iff _ _ _ _).mpr
      ⟨factor comparison.interval.lower * factor comparison.interval.upper, productPositive, product⟩).symm
  have directions := frame.direction_coordinates positive left right leftNonzero rightNonzero
  exact actual.trans ((congrArg (Lifted.positiveTurn comparison.traversal.positive)
    (relative.trans (normalized.trans directions.symm))).trans
      (Lifted.transport_positiveTurn change changePositive positive.2 targetPositive _).symm)

end Purelib.Geometry.Plane.Metric.Gram.Frame

end
