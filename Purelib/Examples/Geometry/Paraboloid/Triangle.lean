module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Triangle
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # A diagonal trim of an implicit paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar renaming Triangle → ParameterTriangle
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The original polynomial equation for the paraboloid. -/
public def equation : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  z.sub ((x.mul x).add (y.mul y))

/-- The original paraboloid retains the three exact sparse polynomial terms. -/
public theorem equation_eq_terms : equation = Sparse.ofTerms
    [⟨.cons 0 (.cons 0 (.cons 1 .nil)), 1⟩, ⟨.cons 0 (.cons 2 (.cons 0 .nil)), -1⟩,
      ⟨.cons 2 (.cons 0 (.cons 0 .nil)), -1⟩] := (rfl)

/-- The ambient box has the unit square as its transverse projection. -/
@[expose] public def ambient : Box :=
  ⟨fun axis => if axis.val = 2 then ⟨-1, 3, by decide +kernel⟩
    else ⟨0, 1, by decide +kernel⟩⟩

/-- The original polynomial reads height minus the sum of the squared transverse coordinates. -/
public theorem equation_eval (point : Fin 3 → Rational) :
    equation.eval point = point 2 - (point 0 * point 0 + point 1 * point 1) := by
  dsimp only [equation]
  rw [Sparse.eval_sub, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul]
  rw [Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_atom]

/-- The positive transverse triangle cuts the unit square along its descending diagonal. -/
public def trim : ParameterTriangle :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

variable (patch : Patch equation ambient 2)

/-- Each actual trim vertex lies in the original admitted parameter box. -/
public theorem verticesInside (position : Fin 3) : patch.Contains (trim.vertex position) := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;>
    exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The triangle is precisely the nonnegative transverse quadrant below the line x + y = 1. -/
public theorem contains_iff (point : Point Rational) :
    trim.Contains point ↔ 0 ≤ point.x ∧ 0 ≤ point.y ∧ point.x + point.y ≤ 1 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, normalized, readback⟩
    have x : point.x = b := by
      rw [← readback]
      change a * 0 + b * 1 + c * 0 = b
      ring1
    have y : point.y = c := by
      rw [← readback]
      change a * 0 + b * 0 + c * 1 = c
      ring1
    rw [x, y]
    refine ⟨hb, hc, ?_⟩
    calc
      b + c = 0 + (b + c) := by ring1
      _ ≤ a + (b + c) := Arithmetic.add_le_add_right_direct ha _
      _ = 1 := by rw [← normalized]; ring1
  · rintro ⟨hx, hy, cut⟩
    refine LiesOnTriangle.ofWeights _ _ _ _ (1 - (point.x + point.y)) point.x point.y
      (Arithmetic.sub_nonneg_direct cut) hx hy (by ring1) ?_
    apply Point.ext
    · change (1 - (point.x + point.y)) * 0 + point.x * 1 + point.y * 0 = point.x
      ring1
    · change (1 - (point.x + point.y)) * 0 + point.x * 0 + point.y * 1 = point.y
      ring1

/-- The off-trim corner is still a true zero of the original graph in the original box. -/
public theorem removedCorner :
    let point : Fin 3 → Rational := fun axis => if axis.val = 2 then 2 else 1
    ambient.Contains point ∧ equation.eval point = 0 ∧ ¬ trim.Contains (patch.project point) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro axis
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · intro retained
    have diagonal := ((contains_iff _).mp retained).2.2
    exact (show ¬ (1 : Rational) + 1 ≤ 1 by decide +kernel) diagonal

/-- The original positive orientation traverses the diagonal from (1, 0) to (0, 1). -/
public theorem diagonal_project (time : Rational) :
    trim.edge 1 time = ⟨1 - time, time⟩ := by
  apply Point.ext
  · change (1 - time) * 1 + time * 0 = 1 - time
    ring1
  · change (1 - time) * 0 + time * 1 = time
    ring1

/-- The exact ambient point over the original forward diagonal clock. -/
@[expose] public def diagonalPoint (time : Rational) (axis : Fin 3) : Rational :=
  if axis.val = 0 then 1 - time
  else if axis.val = 1 then time
  else (1 - time) * (1 - time) + time * time

/-- The oriented diagonal is a curve of genuine zeros of the original polynomial in its ambient box. -/
public theorem diagonal_inside {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    ambient.Contains (diagonalPoint time) ∧ equation.eval (diagonalPoint time) = 0 ∧
      patch.project (diagonalPoint time) = trim.edge 1 time := by
  have backLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have backUpper : 1 - time ≤ 1 := by
    have bound := Arithmetic.sub_le_sub_left_direct lower 1
    exact bound.trans_eq (show (1 : Rational) - 0 = 1 by decide)
  have sideInside : patch.Contains (trim.edge 1 time) :=
    patch.triangle_contains trim (verticesInside patch) (trim.edge_contains 1 time lower upper)
  have clockProject : patch.project (diagonalPoint time) = trim.edge 1 time :=
    (diagonal_project time).symm
  have projectedInside : patch.Contains (patch.project (diagonalPoint time)) :=
    clockProject.symm ▸ sideInside
  refine ⟨?_, ?_, clockProject⟩
  · intro axis
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
    · exact projectedInside.1
    · exact projectedInside.2
    · change (-1 : Rational) ≤ (1 - time) * (1 - time) + time * time ∧
        (1 - time) * (1 - time) + time * time ≤ 3
      refine ⟨?_, ?_⟩
      · exact (show (-1 : Rational) ≤ 0 by decide).trans
          (by
            have bound := Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct backLower backLower)
              (Arithmetic.mul_nonneg_direct lower lower)
            exact (show (0 : Rational) + 0 = 0 by decide) ▸ bound)
      · have front := (Arithmetic.mul_le_mul_of_nonneg_left_direct upper lower).trans_eq
            (Fraction.Field.mul_one_direct _)
        have back := (Arithmetic.mul_le_mul_of_nonneg_left_direct backUpper backLower).trans_eq
            (Fraction.Field.mul_one_direct _)
        have bounded := Arithmetic.add_le_add_direct back front
        rw [show 1 - time + time = 1 by ring1] at bounded
        exact bounded.trans (by decide)
  · rw [equation_eval]
    change ((1 - time) * (1 - time) + time * time) - ((1 - time) * (1 - time) + time * time) = 0
    ring1

/-- The genuine diagonal zero stays within one original bracket width of its finite lifted sample. -/
public theorem diagonal_gap_le (depth : Nat) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    Fraction.abs ((patch.triangleSideLift trim (verticesInside patch) depth 1 lower upper) 2 -
      diagonalPoint time 2) ≤ (1 / 2 : Rational) ^ depth * 4 :=
  let original := diagonal_inside patch lower upper
  patch.triangleSideLift_gap_le trim (verticesInside patch) depth 1 lower upper
    original.1 original.2.1 original.2.2

/-- The determinant-weighted reading of the admitted paraboloid uses its original derivative bank. -/
public def curvatureReading (grid : QuarterPeriod.Quadrature) (depth count : Nat) : Rational :=
  let jet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation ambient)
  patch.triangleCurvature trim (verticesInside patch) jet grid depth count

end Purelib.Examples.Geometry.Paraboloid.Triangle
