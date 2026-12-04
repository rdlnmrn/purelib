module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Differential
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Triangle
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Projected boundary chords of an original implicit triangle side -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}

/-- The affine prediction cancels between a subclock and the displayed endpoint. -/
private theorem abs_affine_gap_le {start middle finish middlePrediction endPrediction : Rational}
    {middleRemainder endRemainder middleError endError clock : Rational}
    (positive : 0 ≤ clock) (parallel : middlePrediction = clock * endPrediction)
    (middleRead : middle - start - middlePrediction = middleRemainder)
    (endRead : finish - start - endPrediction = endRemainder)
    (middlePaid : Fraction.abs middleRemainder ≤ middleError)
    (endPaid : Fraction.abs endRemainder ≤ endError) :
    Fraction.abs (middle - ((1 - clock) * start + clock * finish)) ≤ middleError + clock * endError := by
  have cancellation : middle - ((1 - clock) * start + clock * finish) =
      (middle - start - middlePrediction) - clock * (finish - start - endPrediction) := by
    rw [parallel]
    ring1
  rw [cancellation, middleRead, endRead, sub_eq_add_neg]
  apply (abs_add_le_direct _ _).trans
  rw [abs_neg_direct, abs_mul_direct, abs_of_nonnegative positive]
  exact Arithmetic.add_le_add_direct middlePaid (Arithmetic.mul_le_mul_of_nonneg_left_direct endPaid positive)

/-- The projected boundary departs from its chord only along the original source graph's height.

The anchor, intermediate point and endpoint keep their exact original
source coordinates. The interpolation is taken at the same rational
clock in the target plane. The error uses the two original finite
height remainders and includes the endpoint remainder at its actual
interpolation weight.
-/
public theorem abs_projected_edge_gap_le (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (ranges : DerivativeRanges equation sourceBox)
    (start middle finish : Fin 3 → Rational) {clock : Rational} (lower : 0 ≤ clock)
    (along : first.project middle =
      affineCombination (1 - clock) (first.project start) clock (first.project finish))
    {middleError endError : Rational}
    (middlePaid : Fraction.abs (sampleError ranges source start middle) ≤ middleError)
    (endPaid : Fraction.abs (sampleError ranges source start finish) ≤ endError) :
    let actual := last.project middle
    let chord := affineCombination (1 - clock) (last.project start) clock (last.project finish)
    Fraction.abs (actual.x - chord.x) ≤
      (if (graphAxes target).t = source then middleError + clock * endError else 0) ∧
    Fraction.abs (actual.y - chord.y) ≤
      (if (graphAxes target).r = source then middleError + clock * endError else 0) := by
  let a := first.project start
  let b := first.project middle
  let c := first.project finish
  let J := transitionAt ranges source target start
  have xSpan : b.x - a.x = clock * (c.x - a.x) := by
    have read := congrArg Point.x along
    change b.x = (1 - clock) * a.x + clock * c.x at read
    rw [read]
    ring1
  have ySpan : b.y - a.y = clock * (c.y - a.y) := by
    have read := congrArg Point.y along
    change b.y = (1 - clock) * a.y + clock * c.y at read
    rw [read]
    ring1
  have linear (left right : Rational) :
      left * (b.x - a.x) + right * (b.y - a.y) =
        clock * (left * (c.x - a.x) + right * (c.y - a.y)) := by
    rw [xSpan, ySpan]
    ring1
  have middleRead := transitionAt_chord ranges source target start middle
  have endRead := transitionAt_chord ranges source target start finish
  dsimp only at middleRead endRead
  change (last.project middle).x - (last.project start).x -
      (J.a * (b.x - a.x) + J.b * (b.y - a.y)) =
      (if (graphAxes target).t = source then sampleError ranges source start middle else 0) ∧
    (last.project middle).y - (last.project start).y -
      (J.c * (b.x - a.x) + J.d * (b.y - a.y)) =
      (if (graphAxes target).r = source then sampleError ranges source start middle else 0) at middleRead
  change (last.project finish).x - (last.project start).x -
      (J.a * (c.x - a.x) + J.b * (c.y - a.y)) =
      (if (graphAxes target).t = source then sampleError ranges source start finish else 0) ∧
    (last.project finish).y - (last.project start).y -
      (J.c * (c.x - a.x) + J.d * (c.y - a.y)) =
      (if (graphAxes target).r = source then sampleError ranges source start finish else 0) at endRead
  have component {axis : Fin 3} {x0 x x1 prediction endPrediction : Rational}
      (parallel : prediction = clock * endPrediction)
      (middleValue : x - x0 - prediction =
        (if axis = source then sampleError ranges source start middle else 0))
      (lastValue : x1 - x0 - endPrediction =
        (if axis = source then sampleError ranges source start finish else 0)) :
      Fraction.abs (x - ((1 - clock) * x0 + clock * x1)) ≤
        (if axis = source then middleError + clock * endError else 0) := by
    by_cases hit : axis = source
    · rw [ite_eq_left hit] at middleValue lastValue ⊢
      exact abs_affine_gap_le lower parallel middleValue lastValue middlePaid endPaid
    · rw [ite_eq_right hit] at middleValue lastValue ⊢
      have zeroPaid : Fraction.abs (0 : Rational) ≤ 0 := (abs_of_nonnegative le_rfl).le
      exact (abs_affine_gap_le lower parallel middleValue lastValue zeroPaid zeroPaid).trans_eq (by ring1)
  exact ⟨component (linear J.a J.b) middleRead.1 endRead.1,
    component (linear J.c J.d) middleRead.2 endRead.2⟩

/-- A subclock of an original straight trim side projects to the exact affine combination of its endpoint tags. -/
public theorem edge_affine_subclock (triangle : Triangle) (side : Fin 3)
    (start finish clock : Rational) :
    triangle.edge side ((1 - clock) * start + clock * finish) =
      affineCombination (1 - clock) (triangle.edge side start) clock (triangle.edge side finish) := by
  apply Point.ext <;> dsimp only [Triangle.edge, affineCombination] <;> ring1

/-- Curve points on one original directed trim side lie in the rational band about its projected subchord.

The two edge clocks, their independent bracket depths and the original
triangle side remain explicit. The intermediate point can be an
original zero or a rational bracket sample on that same original
support. Its supplied height remainder and the exact endpoint
remainder pay the two target coordinates at its actual subclock.
-/
public theorem abs_triangleSide_projected_edge_gap_le (first : Patch equation sourceBox source)
    (last : Patch equation targetBox target) (ranges : DerivativeRanges equation sourceBox)
    (triangle : Triangle) (verticesInside : ∀ position, first.Contains (triangle.vertex position))
    (side : Fin 3) {firstClock lastClock : Rational}
    (firstLower : 0 ≤ firstClock) (firstUpper : firstClock ≤ 1)
    (lastLower : 0 ≤ lastClock) (lastUpper : lastClock ≤ 1)
    (firstDepth lastDepth : Nat) {point : Fin 3 → Rational} {clock : Rational} (lower : 0 ≤ clock)
    (onSide : first.project point = triangle.edge side ((1 - clock) * firstClock + clock * lastClock))
    {middleError endError : Rational}
    (middlePaid : let start := first.triangleSideLift triangle verticesInside firstDepth side firstLower firstUpper
      Fraction.abs (sampleError ranges source start point) ≤ middleError)
    (endPaid :
      let start := first.triangleSideLift triangle verticesInside firstDepth side firstLower firstUpper
      let finish := first.triangleSideLift triangle verticesInside lastDepth side lastLower lastUpper
      Fraction.abs (sampleError ranges source start finish) ≤ endError) :
    let start := first.triangleSideLift triangle verticesInside firstDepth side firstLower firstUpper
    let finish := first.triangleSideLift triangle verticesInside lastDepth side lastLower lastUpper
    let actual := last.project point
    let chord := affineCombination (1 - clock) (last.project start) clock (last.project finish)
    Fraction.abs (actual.x - chord.x) ≤
      (if (graphAxes target).t = source then middleError + clock * endError else 0) ∧
    Fraction.abs (actual.y - chord.y) ≤
      (if (graphAxes target).r = source then middleError + clock * endError else 0) := by
  intro start finish
  have firstRead : first.project start = triangle.edge side firstClock :=
    (first.triangleSideLift_inside triangle verticesInside firstDepth side firstLower firstUpper).2
  have lastRead : first.project finish = triangle.edge side lastClock :=
    (first.triangleSideLift_inside triangle verticesInside lastDepth side lastLower lastUpper).2
  have along : first.project point =
      affineCombination (1 - clock) (first.project start) clock (first.project finish) := by
    rw [onSide, edge_affine_subclock, firstRead, lastRead]
  exact abs_projected_edge_gap_le first last ranges start point finish lower along middlePaid endPaid

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
