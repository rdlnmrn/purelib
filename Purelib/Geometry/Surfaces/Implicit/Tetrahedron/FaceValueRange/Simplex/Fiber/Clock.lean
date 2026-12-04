module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex.Fiber
public import Purelib.Approximation.Rational.Bernstein.SignSeparated.Clock
import Purelib.Approximation.Rational.Bernstein.SignSeparated.Regularity
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Sign-separated clocks for the original polynomial on a tetrahedral fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex.RowSigned

open Purelib.Approximation.Rational.Bernstein (SignSeparated)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate
open Sparse.CoefficientPartition (Checked)

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6} {tables : Tables equation box index}
  {saved : Checked tables.polynomial tables.basis} {labels : Fin 4 → Bool}
  {pivot : Fin (equation.totalDegree + 1)}

/-- The separated Bernstein evaluator is the original spatial equation at every closed fiber clock. -/
public theorem restrict_bernsteinValue (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels) (time : Rational) (below : 0 ≤ time)
    (above : time ≤ 1) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time =
      SignSeparated.bernsteinValue (fiberCoefficients tables saved fiber) time :=
  (restrict_eq_fiberCoefficients tables saved (homogeneous (saved := saved) (pivot := pivot) checked)
    fiber time below above).trans (SignSeparated.bernsteinValue_eq _ _).symm

/-- The original initial fiber reading is its grouped constant coefficient. -/
private theorem first_read (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) 0 =
      fiberCoefficients tables saved fiber 0 :=
  (restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber 0 le_rfl
    (by decide +kernel)).trans (SignSeparated.bernsteinValue_zero _)

/-- The original terminal fiber reading is its grouped highest coefficient. -/
private theorem last_read (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels) :
    fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) 1 =
      fiberCoefficients tables saved fiber (Fin.last equation.totalDegree) :=
  (restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber 1
    (by decide +kernel) le_rfl).trans (SignSeparated.bernsteinValue_one _)

/-- Uniform signed groups and the actual two face signs certify the normalized fiber clock. -/
public theorem signSeparated (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation)) :
    SignSeparated (fiberCoefficients tables saved fiber) pivot := by
  refine ⟨before (saved := saved) checked fiber, after (saved := saved) checked fiber, ?_, ?_⟩
  · rw [← first_read (saved := saved) (pivot := pivot) checked fiber, fiber.restrict_zero]
    exact faces.negative fiber.first fiber.first_off
  · rw [← last_read (saved := saved) (pivot := pivot) checked fiber, fiber.restrict_one]
    exact faces.positive fiber.last fiber.last_off

/-- Start the original polynomial bracket with the exact first and last coefficients of this same fiber. -/
public def bracket (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation)) :
    Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0 :=
  let signs := signSeparated (saved := saved) checked fiber faces
  Bracket.ofValues ⟨0, 1, by decide +kernel⟩ (fiberCoefficients tables saved fiber 0)
    (fiberCoefficients tables saved fiber (Fin.last equation.totalDegree))
    (first_read (saved := saved) (pivot := pivot) checked fiber).symm
    (last_read (saved := saved) (pivot := pivot) checked fiber).symm signs.firstNegative.le signs.lastPositive.le

/-- The sign-separated clock retains an exact original zero in any bracket of that original polynomial. -/
public theorem bracket_contains_zero (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation))
    (retained : Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0)
    (lowerUnit : 0 ≤ retained.interval.lower) (upperUnit : retained.interval.upper ≤ 1)
    {time : Rational} (positive : 0 < time) (beforeOne : time < 1)
    (zero : fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time = 0) :
    retained.interval.Contains time := by
  let read := restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber
  let same := Bracket.ofValues (map := SignSeparated.bernsteinValue (fiberCoefficients tables saved fiber))
    retained.interval retained.lowerValue retained.upperValue
    (retained.lower_eq.trans (read _ lowerUnit (retained.interval.valid.trans upperUnit)))
    (retained.upper_eq.trans (read _ (lowerUnit.trans retained.interval.valid) upperUnit))
    retained.below retained.above
  exact (signSeparated (saved := saved) checked fiber faces).originalBracket_contains_zero
    same lowerUnit upperUnit positive beforeOne ((read _ positive.le beforeOne.le).symm.trans zero)

/-- The normalized clock proves uniqueness of actual original zeros without monotonicity of the original value. -/
public theorem unique_zero (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation))
    {left right : Rational} (leftInside : 0 ≤ left ∧ left ≤ 1) (rightInside : 0 ≤ right ∧ right ≤ 1)
    (leftZero : fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) left = 0)
    (rightZero : fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) right = 0) :
    left = right := by
  let read := restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber
  have inside {time : Rational} (closed : 0 ≤ time ∧ time ≤ 1)
      (zero : fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time = 0) :
      0 < time ∧ time < 1 := by
    constructor
    · exact ⟨closed.1, fun reversed => by
        have eq := Basic.le_antisymm _ _ reversed closed.1
        rw [eq, fiber.restrict_zero] at zero
        have negative := faces.negative fiber.first fiber.first_off
        rw [zero] at negative
        exact negative.2 negative.1⟩
    · exact ⟨closed.2, fun reversed => by
        have eq := Basic.le_antisymm _ _ closed.2 reversed
        rw [eq, fiber.restrict_one] at zero
        have positive := faces.positive fiber.last fiber.last_off
        rw [zero] at positive
        exact positive.2 positive.1⟩
  have boundsLeft := inside leftInside leftZero
  have boundsRight := inside rightInside rightZero
  exact (signSeparated (saved := saved) checked fiber faces).bernsteinZero_unique
    boundsLeft.1 boundsLeft.2 boundsRight.1 boundsRight.2
    ((read _ leftInside.1 leftInside.2).symm.trans leftZero)
    ((read _ rightInside.1 rightInside.2).symm.trans rightZero)

/-- A small original residual guarantees a positive original gradient component along the fiber.

The sign-separated evaluator supplies forward secants within the retained
clock window. The exact quadratic polynomial remainder then transfers their
bound to the original ambient derivative at the same clock.
-/
public theorem fiberDerivative_ge_of_small
    (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val (saved.candidate.rows.get row))
    (fiber : TetraFiber labels) (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation))
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1)
    {time radius span : Rational} (inside : window.Contains time) (headroom : time < window.upper)
    (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius) (widths : ∀ axis, (box.axis axis).width ≤ span)
    (small :
      let scale := SignSeparated.clockScaleFloor pivot window
      let floor := SignSeparated.secantFloor (fiberCoefficients tables saved fiber) pivot
        (SignSeparated.ratioWindow window positive beforeOne)
      Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) /
        scale * (equation.totalDegree : Rational) ≤ scale * floor / 2) :
    let scale := SignSeparated.clockScaleFloor pivot window
    let floor := SignSeparated.secantFloor (fiberCoefficients tables saved fiber) pivot
      (SignSeparated.ratioWindow window positive beforeOne)
    let point := (fiber.atTime time (positive.le.trans inside.1) (inside.2.trans beforeOne.le)).position
      (box.tetrahedronVertices index)
    scale * floor / 2 ≤ fiberDerivative equation fiber (box.tetrahedronVertices index)
      (spatialCoordinate point) := by
  let signs := signSeparated (saved := saved) checked fiber faces
  let read := restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber
  have lower := positive.le.trans inside.1
  have upper := inside.2.trans beforeOne.le
  rw [read _ lower upper] at small
  apply fiberDerivative_ge_of_forward_secants box index fiber lower headroom beforeOne.le magnitudes widths
  intro next ordered nextUpper
  have nextInside : window.Contains next := ⟨inside.1.trans ordered.le, nextUpper⟩
  rw [read next (lower.trans ordered.le) (nextUpper.trans beforeOne.le), read time lower upper]
  exact signs.original_secant_floor_of_small window positive beforeOne inside nextInside ordered.le small

end Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex.RowSigned
