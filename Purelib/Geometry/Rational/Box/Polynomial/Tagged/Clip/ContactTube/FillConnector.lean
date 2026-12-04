module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillWindow
-- Identify both physical coordinates and the original exit-clock construction.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
import Purelib.Data.Rat.Interval.Arithmetic

/-! # Exact saved exit connectors stay in the original uncertain contact ribbon -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- The original port's literal transverse coordinate stays in its selected clock interval. -/
private theorem portTime_contains {box : Box} (entry : Axis) (exit : ContactPort model box)
    {parameter : Rational} (inside : exit.bracket.interval.Contains parameter) :
    (if axisIndex entry = axisIndex exit.axis then Interval.Arithmetic.constant exit.clock
      else exit.bracket.interval).Contains (entry.other.read (exit.point parameter)) := by
  rcases exit with ⟨axis, upper, rising, bracket⟩
  unfold ContactPort.point
  cases entry <;> cases axis
  · rw [ite_eq_left rfl]
    exact ⟨le_rfl, le_rfl⟩
  · have different : axisIndex Axis.x ≠ axisIndex Axis.y := by
      change (0 : Fin 2) ≠ 1
      decide +kernel
    rw [ite_eq_right different]
    exact inside
  · have different : axisIndex Axis.y ≠ axisIndex Axis.x := by
      change (1 : Fin 2) ≠ 0
      decide +kernel
    rw [ite_eq_right different]
    exact inside
  · rw [ite_eq_left rfl]
    exact ⟨le_rfl, le_rfl⟩

/-- The retained exit bracket projects to the same original uncertain forward clock. -/
public theorem exitPort_time {parameter : Rational}
    (inside : (piece.port true).bracket.interval.Contains parameter) :
    piece.exitClock.Contains (timeAt piece ((piece.port true).point parameter)) := by
  unfold ContactPiece.exitClock timeAt
  exact orientedRange_contains piece.forwardClock
    (portTime_contains (piece.port false).axis (piece.port true) inside)

/-- Every actual saved exit-bracket point belongs to the original uncertain ribbon. -/
public theorem exitPort_in_ribbon {parameter : Rational}
    (inside : (piece.port true).bracket.interval.Contains parameter) :
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains ((piece.port true).point parameter) := by
  let mark := (piece.port true).point parameter
  have forward : piece.exitClock.Contains (timeAt piece mark) := exitPort_time piece inside
  have box := piece.port_point_inside true inside
  have pivot : (pivotSpan piece).Contains (pivotAt piece mark) := by
    unfold pivotSpan pivotAt
    cases (piece.port false).axis
    · exact ⟨box.1, box.2.1⟩
    · exact ⟨box.2.2.1, box.2.2.2⟩
  have same : point piece (timeAt piece mark) (pivotAt piece mark) = mark := point_readback piece mark
  have contained := tubeBox_contains piece forward pivot
  rw [same] at contained
  exact contained

/-- The actual rational cap joining the last central bracket to the original exit tag lies within the paid ribbon. -/
public theorem exitConnector_inside (anchor : Bracket (value piece piece.exitClock.lower) 0)
    (within : anchor.interval.Refines (pivotSpan piece)) {parameter : Rational}
    (parameterInside : 0 ≤ parameter ∧ parameter ≤ 1) :
    let first := point piece piece.exitClock.lower (Bisection.midpoint anchor.interval)
    let last := (piece.port true).tag
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains (Affine.line first (last - first) parameter) := by
  let first := point piece piece.exitClock.lower (Bisection.midpoint anchor.interval)
  let last := (piece.port true).tag
  have start : (tubeBox piece piece.exitClock (pivotSpan piece)).Contains first :=
    tubeBox_contains piece ⟨le_rfl, piece.exitClock.valid⟩
      ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  have finish : (tubeBox piece piece.exitClock (pivotSpan piece)).Contains last :=
    exitPort_in_ribbon piece (piece.port true).midpoint_inside
  exact Box.contains_line start finish parameterInside

/-- An exact mate key agrees on the same saved physical endpoint of the original connector. -/
public theorem exitConnector_to_mate_inside {nextCell : ClipCell model source} {nextDepth : Nat}
    (next : ContactPiece nextCell nextDepth) (same : (piece.port true).key = (next.port false).key)
    (anchor : Bracket (value piece piece.exitClock.lower) 0) (within : anchor.interval.Refines (pivotSpan piece))
    {parameter : Rational} (parameterInside : 0 ≤ parameter ∧ parameter ≤ 1) :
    let first := point piece piece.exitClock.lower (Bisection.midpoint anchor.interval)
    let last := (next.port false).tag
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains (Affine.line first (last - first) parameter) := by
  dsimp only
  rw [← (piece.port true).tag_eq_of_key_eq (next.port false) same]
  exact exitConnector_inside piece anchor within parameterInside

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
