module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.Simplex.Fiber.Clock
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Residual stability on the original sign-separated tetrahedral fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex.RowSigned

open Purelib.Polynomial.Ascending.Rational.Bernstein (SignSeparated)
open Purelib.Polynomial.Ascending.Rational.Bernstein.SignSeparated (clockScaleFloor secantFloor ratioWindow)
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
variable {saved : Checked tables.polynomial tables.basis} {labels : Fin 4 → Bool}
variable {pivot : Fin (equation.totalDegree + 1)}

/-- The rational clock padding uses the same original grouped coefficients and retained affine window. -/
public def residualPad (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis)
    (fiber : TetraFiber labels) (pivot : Fin (equation.totalDegree + 1))
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1) (residual : Rational) : Rational :=
  (residual / clockScaleFloor pivot window) /
    secantFloor (fiberCoefficients tables saved fiber) pivot (ratioWindow window positive beforeOne)

/-- Read the two factors in the payment for the exact retained grouped coefficients. -/
public theorem residualPad_eq (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis)
    (fiber : TetraFiber labels) (pivot : Fin (equation.totalDegree + 1))
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1) (residual : Rational) :
    residualPad tables saved fiber pivot window positive beforeOne residual =
      (residual / clockScaleFloor pivot window) /
        secantFloor (fiberCoefficients tables saved fiber) pivot (ratioWindow window positive beforeOne) := (rfl)

/-- Both normalization and slope floors preserve nonnegativity of the supplied original residual. -/
public theorem residualPad_nonnegative (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation))
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1)
    {residual : Rational} (nonnegative : 0 ≤ residual) :
    0 ≤ residualPad tables saved fiber pivot window positive beforeOne residual :=
  Field.div_nonneg_direct
    (Field.div_nonneg_direct nonnegative (SignSeparated.clockScaleFloor_pos pivot window positive beforeOne).le)
    ((signSeparated (saved := saved) checked fiber faces).affineSecantFloor_positive window positive beforeOne).le

/-- An actual original residual pays proximity to the retained original fiber bracket.

The proof uses the exact grouped coefficient readback on the same clock
interval. The supplied bracket retains its original equation endpoint
values and may come from any depth of its original bisection.
-/
public theorem bracket_contains_of_residual (checked : ∀ row, RowSigned labels equation.totalDegree pivot.val
    (saved.candidate.rows.get row)) (fiber : TetraFiber labels)
    (faces : FaceSigns (box.tetrahedronVertices index) labels (spatialEval equation))
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1)
    (retained : Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0)
    (nested : retained.interval.Refines window) {time residual : Rational} (inside : window.Contains time)
    (small : Fraction.abs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual) :
    let pad := residualPad tables saved fiber pivot window positive beforeOne residual
    retained.interval.lower - pad ≤ time ∧ time ≤ retained.interval.upper + pad := by
  let read := restrict_bernsteinValue (saved := saved) (pivot := pivot) checked fiber
  let first := retained.interval.lower
  let last := retained.interval.upper
  have firstIn : window.Contains first := ⟨nested.1, retained.interval.valid.trans nested.2⟩
  have lastIn : window.Contains last := ⟨nested.1.trans retained.interval.valid, nested.2⟩
  have unit {clock : Rational} (belongs : window.Contains clock) : 0 ≤ clock ∧ clock ≤ 1 :=
    ⟨positive.le.trans belongs.1, belongs.2.trans beforeOne.le⟩
  let view := Bracket.ofValues (map := SignSeparated.bernsteinValue (fiberCoefficients tables saved fiber))
    retained.interval retained.lowerValue retained.upperValue
    (retained.lower_eq.trans (read first (unit firstIn).1 (unit firstIn).2))
    (retained.upper_eq.trans (read last (unit lastIn).1 (unit lastIn).2))
    retained.below retained.above
  have actual := read time (unit inside).1 (unit inside).2
  exact (signSeparated (saved := saved) checked fiber faces).originalBracket_contains_of_residual
    window positive beforeOne view nested inside (actual ▸ small)

end Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex.RowSigned
