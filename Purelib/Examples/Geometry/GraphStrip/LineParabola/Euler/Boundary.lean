module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Area
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Actual directed original smooth boundary samples and their conformal connection readbacks -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean (slopeKernel)
open Purelib.Integration.Partition renaming Interval → Clock

/-- The actual wall height and bottom y-coordinate determine the original vertical parameter interval. -/
private def wallSpan (point : Point Rational) (inside : 0 ≤ point.y) : Bounds := ⟨0, point.y, inside⟩

/-- The left exterior wall runs downward along the original endpoint of the line. -/
public def leftWall (depth : Nat) : Rational :=
  let inside : 0 ≤ upperLeft.y := (by decide +kernel : (0 : Rational) ≤ 1 / 4).trans
    (original_heights 0 (by decide +kernel)).1.1
  Clock.taggedReading (Clock.dyadic (wallSpan upperLeft inside) depth) (vertical upperLeft.x false)

/-- The right exterior wall runs upward along the original endpoint of the parabola. -/
public def rightWall (depth : Nat) : Rational :=
  let inside : 0 ≤ upperRight.y := (by decide +kernel : (0 : Rational) ≤ 1 / 4).trans
    (original_heights 1 (by decide +kernel)).2.1
  Clock.taggedReading (Clock.dyadic (wallSpan upperRight inside) depth) (vertical upperRight.x true)

/-- Retain the actual zero-height bottom wall in the forward exterior direction. -/
public def bottomWall (depth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic extent depth) bottom

/-- A constant original wall coefficient reads its signed value times the exact wall height. -/
private theorem constant_read (span : Bounds) (depth : Nat) (value : Rational) :
    Clock.taggedReading (Clock.dyadic span depth) (fun _ => value) = (span.upper - span.lower) * value := by
  have paid := (Clock.dyadic_chain span depth).taggedReading_bounds (Clock.dyadic_ordered span depth)
    (fun _ => value) (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _⟩)
  exact Basic.le_antisymm _ _ paid.2 paid.1

/-- The actual left wall pays the original outgoing conformal endpoint term. -/
public theorem leftWall_read (depth : Nat) : leftWall depth = FirstAxis.primitive (ordinate line) 0 := by
  unfold leftWall
  let span : Bounds := wallSpan upperLeft ((by decide +kernel : (0 : Rational) ≤ 1 / 4).trans
    (original_heights 0 (by decide +kernel)).1.1)
  have same : Clock.taggedReading (Clock.dyadic span depth) (vertical upperLeft.x false) =
      Clock.taggedReading (Clock.dyadic span depth) (fun _ => -FirstAxis.reciprocal 0) :=
    Clock.taggedReading_congr _ (fun cell _ => (vertical_read _ cell.start (by decide +kernel) false).trans (by
      change (-1 : Rational) * FirstAxis.reciprocal 0 = _
      ring1))
  exact same.trans ((constant_read span depth _).trans (by
    change (ordinate line 0 - 0) * -FirstAxis.reciprocal 0 = -(ordinate line 0 * FirstAxis.reciprocal 0)
    ring1))

/-- The actual right wall pays the negative original incoming conformal endpoint term. -/
public theorem rightWall_read (depth : Nat) : rightWall depth = -FirstAxis.primitive (ordinate parabola) 1 := by
  unfold rightWall
  let span : Bounds := wallSpan upperRight ((by decide +kernel : (0 : Rational) ≤ 1 / 4).trans
    (original_heights 1 (by decide +kernel)).2.1)
  have same : Clock.taggedReading (Clock.dyadic span depth) (vertical upperRight.x true) =
      Clock.taggedReading (Clock.dyadic span depth) (fun _ => FirstAxis.reciprocal 1) :=
    Clock.taggedReading_congr _ (fun cell _ => (vertical_read _ cell.start (by decide +kernel) true).trans
      (Fraction.Field.one_mul _))
  exact same.trans ((constant_read span depth _).trans (by
    change (ordinate parabola 1 - 0) * FirstAxis.reciprocal 1 = -(-(ordinate parabola 1 * FirstAxis.reciprocal 1))
    ring1))

/-- The retained bottom wall reads its actual zero periodic connection contribution. -/
public theorem bottomWall_read (depth : Nat) : bottomWall depth = 0 := by
  unfold bottomWall
  have same : Clock.taggedReading (Clock.dyadic extent depth) bottom =
      Clock.taggedReading (Clock.dyadic extent depth) (fun _ => 0) :=
    Clock.taggedReading_congr _ (fun cell member =>
      bottom_read cell.start (Clock.dyadic_contained extent depth member).1.1)
  exact same.trans ((constant_read extent depth 0).trans (by ring1))

/-- The actual smooth line is read on the safe original exterior arc through its own original metric. -/
@[expose] public def leftArc (candidate : Cut crossing) (depth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic (leftSpan candidate) depth) (geodesic line)

/-- The actual smooth parabola is read on the safe original exterior arc through the same original metric. -/
@[expose] public def rightArc (candidate : Cut crossing) (depth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) (geodesic parabola)

/-- The original intrinsic line reading has exactly its independently derived conformal connection coefficient. -/
public theorem leftArc_read (candidate : Cut crossing) (depth : Nat) :
    leftArc candidate depth =
      Clock.taggedReading (Clock.dyadic (leftSpan candidate) depth) (FirstAxis.top (slope line)) := by
  unfold leftArc
  apply Clock.taggedReading_congr
  intro cell member
  have inside := left_inside candidate (Clock.dyadic_contained (leftSpan candidate) depth member).1
  rw [geodesic_read _ _ inside.1, line_second]
  dsimp only [FirstAxis.top, FirstAxis.reciprocal]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original intrinsic parabolic reading has both its original smooth shape and conformal connection. -/
public theorem rightArc_read (candidate : Cut crossing) (depth : Nat) :
    rightArc candidate depth =
      -Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) slopeKernel +
        Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) (FirstAxis.top (slope parabola)) := by
  let cells := Clock.dyadic (rightSpan candidate) depth
  have same : rightArc candidate depth =
      Clock.taggedReading cells
        (fun time => (-1 : Rational) * slopeKernel time + FirstAxis.top (slope parabola) time) := by
    unfold rightArc
    apply Clock.taggedReading_congr
    intro cell member
    have inside := right_inside candidate (Clock.dyadic_contained (rightSpan candidate) depth member).1
    rw [geodesic_read _ _ inside.1, parabola_second, parabola_slope]
    dsimp only [FirstAxis.top, FirstAxis.reciprocal, slopeKernel]
    rw [parabola_slope]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [same, Clock.taggedReading_linear]
  ring1

/-- The unresolved positive shape leg is paid by the original bracket width. -/
public theorem omittedShape (candidate : Cut crossing) (depth : Nat) :
    let read := Clock.taggedReading (Clock.dyadic (omittedSlopes candidate) depth) slopeKernel
    0 ≤ read ∧ read ≤ (middleSpan candidate).width := by
  let span := omittedSlopes candidate
  have bounds (time : Rational) : 0 ≤ slopeKernel time ∧ slopeKernel time ≤ 1 := by
    have norm : (1 : Rational) ≤ 1 + time ^ 2 :=
      (by decide +kernel : (1 : Rational) = 1 + 0).trans_le (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.sq_nonneg_direct _))
    have positive : (0 : Rational) < 1 := by decide +kernel
    exact ⟨(Field.inv_pos_direct (positive.trans_le norm)).le,
      (Field.inv_le_inv_of_pos_direct positive norm).trans_eq (by decide +kernel)⟩
  have paid := (Clock.dyadic_chain span depth).taggedReading_bounds (Clock.dyadic_ordered span depth)
    slopeKernel (fun cell _ => bounds cell.start)
  have size : span.width ≤ (middleSpan candidate).width :=
    Arithmetic.sub_le_sub_left_direct candidate.inside.1 (middleSpan candidate).upper
  exact ⟨((by ring1 : (0 : Rational) = (span.upper - span.lower) * 0).trans_le paid.1),
    (paid.2.trans_eq (by change (span.upper - span.lower) * 1 = span.upper - span.lower; ring1)).trans size⟩

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
